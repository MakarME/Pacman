# pacman_hard_antistack.py
# Python 3.10+ / pygame 2.x
import math
import random
import sys
import collections
import pygame

# ----------------------------
# Конфиг
# ----------------------------
TILE = 24
GRID_W, GRID_H = 31, 29
SCREEN_W, SCREEN_H = GRID_W * TILE, GRID_H * TILE
TARGET_FPS = 60

# Скорости (пикс/сек, кадрово-независимо)
PAC_SPEED_PPS   = 144   # ~6 тайлов/сек
GHOST_SPEED_PPS = 144

# Параметры запаха (в секундах)
SCENT_DEPOSIT_PER_SEC = 10.0
SCENT_DECAY_LAMBDA    = 1.1
SCENT_SPREAD_FRACTION = 0.22

DOT_COLOR = (240, 200, 40)
WALL = (20, 40, 90)
PATH = (15, 15, 20)
PAC_COLOR = (255, 230, 50)
GHOST_COLORS = [(240,80,80),(80,200,240),(240,120,220),(160,250,160)]
TEXT = (230, 230, 230)

DIR_KEYS = {
    pygame.K_RIGHT: (1,0), pygame.K_d: (1,0),
    pygame.K_LEFT: (-1,0),  pygame.K_a: (-1,0),
    pygame.K_DOWN: (0,1),   pygame.K_s: (0,1),
    pygame.K_UP: (0,-1),    pygame.K_w: (0,-1),
}
DIRS = [(1,0),(-1,0),(0,1),(0,-1)]
PERP = {(1,0):(0,1,0,-1), (-1,0):(0,1,0,-1), (0,1):(1,0,-1,0), (0,-1):(1,0,-1,0)}

# ----------------------------
# Генерация braid-лабиринта (без тупиков)
# ----------------------------
def gen_maze(w, h, braid=True, braid_bias=0.75):
    grid = [[0]*w for _ in range(h)]
    sx, sy = (random.randrange(1, w, 2), random.randrange(1, h, 2))
    grid[sy][sx] = 1
    frontier = []
    def add_frontier(x,y):
        for dx,dy in [(2,0),(-2,0),(0,2),(0,-2)]:
            nx, ny = x+dx, y+dy
            if 1 <= nx < w-1 and 1 <= ny < h-1 and grid[ny][nx] == 0:
                frontier.append((nx,ny,x,y))
    add_frontier(sx, sy)

    while frontier:
        i = random.randrange(len(frontier))
        x, y, px, py = frontier.pop(i)
        if grid[y][x] == 0:
            grid[y][x] = 1
            grid[(y+py)//2][(x+px)//2] = 1
            add_frontier(x,y)

    if braid:
        changed=True
        while changed:
            changed=False
            dead=[]
            for y in range(1,h-1):
                for x in range(1,w-1):
                    if grid[y][x]==1:
                        if sum(1 for dx,dy in DIRS
                               if 0<=x+dx<w and 0<=y+dy<h and grid[y+dy][x+dx]==1) == 1:
                            dead.append((x,y))
            if not dead: break
            random.shuffle(dead)
            for x,y in dead:
                candidates=[]
                for dx,dy in DIRS:
                    wx, wy = x+dx, y+dy
                    bx, by = x+2*dx, y+2*dy
                    if 0<=bx<w and 0<=by<h and grid[wy][wx]==0 and grid[by][bx]==1:
                        candidates.append((wx,wy))
                if candidates:
                    wx, wy = random.choice(candidates if random.random()>braid_bias else sorted(candidates))
                    grid[wy][wx]=1
                    changed=True
    return grid

# ----------------------------
# Утилиты
# ----------------------------
def grid_to_px(gx, gy):
    return gx*TILE + TILE//2, gy*TILE + TILE//2

def manhattan(a, b):
    return abs(a[0]-b[0]) + abs(a[1]-b[1])

def line_clear_row_col(maze, a, b):
    (x1,y1), (x2,y2) = a, b
    if x1 == x2:
        step = 1 if y2>y1 else -1
        for y in range(y1+step, y2, step):
            if maze[y][x1] == 0: return False
        return True
    if y1 == y2:
        step = 1 if x2>x1 else -1
        for x in range(x1+step, x2, step):
            if maze[y1][x] == 0: return False
        return True
    return False

def neighbors_passable(maze, x, y):
    out=[]
    for dx,dy in DIRS:
        nx, ny = x+dx, y+dy
        if 0<=nx<GRID_W and 0<=ny<GRID_H and maze[ny][nx]==1:
            out.append((nx,ny))
    return out

def degree(maze, x, y):
    return sum(1 for dx,dy in DIRS
               if 0<=x+dx<GRID_W and 0<=y+dy<GRID_H and maze[y+dy][x+dx]==1)

def is_junction(maze, x, y):
    return maze[y][x]==1 and degree(maze,x,y) >= 3

def bfs_next_step_towards(maze, start, goal):
    if start == goal: return (0,0)
    sx, sy = start
    gx, gy = goal
    q = collections.deque()
    q.append((sx,sy))
    prev = { (sx,sy): None }
    while q:
        x,y = q.popleft()
        if (x,y) == (gx,gy): break
        for nx,ny in neighbors_passable(maze, x, y):
            if (nx,ny) not in prev:
                prev[(nx,ny)] = (x,y)
                q.append((nx,ny))
    if (gx,gy) not in prev: return None
    cur = (gx,gy)
    while prev[cur] and prev[cur] != (sx,sy):
        cur = prev[cur]
    return (cur[0]-sx, cur[1]-sy)

# ----------------------------
# Базовый сегментный движок
# ----------------------------
class SegmentMover:
    def __init__(self, speed_pps):
        self.speed_pps = speed_pps
        self.gx = self.gy = 0
        self.x = self.y = 0.0
        self.dir = (0,0)
        self.moving = False
        self.target_px = (0.0, 0.0)

    def at_center_px(self):
        cx, cy = grid_to_px(self.gx, self.gy)
        return abs(self.x - cx) < 0.001 and abs(self.y - cy) < 0.001

    def snap_to_center(self):
        cx, cy = grid_to_px(self.gx, self.gy)
        self.x, self.y = float(cx), float(cy)

    def begin_segment(self, d):
        self.dir = d
        self.moving = True
        tx = (self.gx + d[0]) * TILE + TILE//2
        ty = (self.gy + d[1]) * TILE + TILE//2
        self.target_px = (float(tx), float(ty))

    def advance(self, dt):
        if not self.moving: return False
        tx, ty = self.target_px
        dx = tx - self.x
        dy = ty - self.y
        dist = math.hypot(dx, dy)
        step = self.speed_pps * dt
        if dist <= step:
            self.x, self.y = tx, ty
            self.gx += self.dir[0]
            self.gy += self.dir[1]
            self.moving = False
            return True
        else:
            self.x += (dx / dist) * step
            self.y += (dy / dist) * step
            return False

# ----------------------------
# Пакмен
# ----------------------------
class Pacman(SegmentMover):
    def __init__(self, maze):
        super().__init__(PAC_SPEED_PPS)
        self.maze = maze
        self.hold_dir = None
        self.tap_queue = None
        self.spawn()

    def spawn(self):
        for r in range(10, 2, -1):
            for y in range(GRID_H//2 - r, GRID_H//2 + r):
                for x in range(GRID_W//2 - r, GRID_W//2 + r):
                    if 0<=x<GRID_W and 0<=y<GRID_H and self.maze[y][x]==1:
                        self.gx, self.gy = x, y
                        self.snap_to_center()
                        self.dir = (0,0)
                        self.moving = False
                        self.hold_dir = None
                        self.tap_queue = None
                        return

    def can_move(self, d):
        nx, ny = self.gx + d[0], self.gy + d[1]
        return 0<=nx<GRID_W and 0<=ny<GRID_H and self.maze[ny][nx]==1

    def handle_input(self, events, keys):
        held = None
        for k, d in DIR_KEYS.items():
            if keys[k]:
                held = d
                break
        self.hold_dir = held
        for e in events:
            if e.type == pygame.KEYDOWN and e.key in DIR_KEYS:
                self.tap_queue = DIR_KEYS[e.key]

    def try_start_segment(self, d, one_step):
        if d == (0,0) or not self.can_move(d) or not self.at_center_px(): 
            return False
        self.begin_segment(d)
        self.one_step_mode = one_step
        return True

    def update(self, dt):
        if not self.moving and self.at_center_px():
            started = False
            if self.tap_queue:
                started = self.try_start_segment(self.tap_queue, one_step=True)
                self.tap_queue = None
            if not started and self.hold_dir:
                self.try_start_segment(self.hold_dir, one_step=False)
        finished = self.advance(dt)
        if finished and getattr(self, 'one_step_mode', False):
            self.dir = (0,0)
            self.moving = False
            self.one_step_mode = False

    def draw(self, surf):
        pygame.draw.circle(surf, PAC_COLOR, (int(self.x), int(self.y)), TILE//2 - 2)

# ----------------------------
# Привид
# ----------------------------
class Ghost(SegmentMover):
    def __init__(self, maze, gx, gy, color, rules):
        super().__init__(GHOST_SPEED_PPS)
        self.maze = maze
        self.gx, self.gy = gx, gy
        self.x, self.y = map(float, grid_to_px(gx, gy))
        self.color = color
        self.rules = rules
        self.dir = random.choice(DIRS)
        self.moving = False

        # FSM: patrol | hunt | chase
        self.mode = 'patrol'
        self.chase_timer = 0.0
        self.hunt_timer  = 0.0
        self.cooldown_timer = 0.0
        self.decision_timer = random.uniform(0.0, 0.08)  # стартовый рассинхрон

        # Роль/цель (Hard)
        self.role = None
        self.target_cell = None

    def neighbors(self, gx, gy):
        out=[]
        for d in DIRS:
            nx, ny = gx + d[0], gy + d[1]
            if 0<=nx<GRID_W and 0<=ny<GRID_H and self.maze[ny][nx]==1:
                out.append((nx,ny,d))
        return out

    def sees_pac(self, game):
        px, py = game.pac.gx, game.pac.gy
        dist = manhattan((self.gx,self.gy), (px,py))
        if dist > self.rules['vision_range']: return False
        if self.rules['vision_mode'] == 'rowcol':
            return line_clear_row_col(self.maze, (self.gx,self.gy), (px,py))
        if line_clear_row_col(self.maze, (self.gx,self.gy), (px,py)): return True
        return dist <= self.rules['nearby_radius']

    def local_scent_max(self, game, radius):
        best = (self.gx, self.gy)
        bestv = game.pac_scent[self.gy][self.gx]
        for dy in range(-radius, radius+1):
            for dx in range(-radius, radius+1):
                if abs(dx)+abs(dy) > radius: continue
                x, y = self.gx+dx, self.gy+dy
                if 0<=x<GRID_W and 0<=y<GRID_H and self.maze[y][x]==1:
                    v = game.pac_scent[y][x]
                    if v > bestv:
                        bestv = v
                        best = (x,y)
        return best, bestv

    def update_mode(self, game, dt):
        if self.cooldown_timer > 0:   self.cooldown_timer = max(0.0, self.cooldown_timer - dt)
        if self.decision_timer > 0:   self.decision_timer = max(0.0, self.decision_timer - dt)
        if self.hunt_timer > 0:       self.hunt_timer = max(0.0, self.hunt_timer - dt)

        # Chase имеет приоритет
        if self.cooldown_timer == 0 and self.sees_pac(game):
            self.mode = 'chase'
            self.chase_timer = self.rules['chase_duration_s']
            self.hunt_timer = 0.0
        else:
            if self.mode == 'chase':
                if self.chase_timer > 0.0:
                    self.mode = 'hunt'
                    self.hunt_timer = max(self.hunt_timer, min(2.0, self.chase_timer))
                else:
                    self.mode = 'patrol'
                    self.cooldown_timer = self.rules['cooldown_s']
            self.chase_timer = max(0.0, self.chase_timer - dt)

            if self.mode != 'chase':
                (sx,sy), sval = self.local_scent_max(game, self.rules['scent_scan_radius'])
                if sval >= self.rules['scent_whiff_threshold']:
                    self.mode = 'hunt'
                    if self.hunt_timer == 0.0:
                        self.hunt_timer = self.rules['hunt_duration_s']
                elif self.mode == 'hunt' and self.hunt_timer == 0.0:
                    self.mode = 'patrol'

    # --- вспомогательные штрафы/бонусы против "стека" ---
    def _tail_count(self, game, d, max_dist=2):
        count = 0
        if d == (1,0):
            for g in game.ghosts:
                if g is self: continue
                if g.gy == self.gy and self.gx < g.gx <= self.gx + max_dist:
                    count += 1
        elif d == (-1,0):
            for g in game.ghosts:
                if g is self: continue
                if g.gy == self.gy and self.gx > g.gx >= self.gx - max_dist:
                    count += 1
        elif d == (0,1):
            for g in game.ghosts:
                if g is self: continue
                if g.gx == self.gx and self.gy < g.gy <= self.gy + max_dist:
                    count += 1
        elif d == (0,-1):
            for g in game.ghosts:
                if g is self: continue
                if g.gx == self.gx and self.gy > g.gy >= self.gy - max_dist:
                    count += 1
        return count

    def _side_sign(self, center, pd, cell):
        # знак "с какой стороны от оси" находится клетка относительно направления pd
        cx, cy = center
        x, y = cell
        return (x - cx) * pd[1] - (y - cy) * pd[0]  # псевдоскаляр

    def choose_dir(self, game):
        if self.decision_timer > 0.0 or self.moving or not self.at_center_px():
            return
        self.decision_timer = self.rules['decision_interval_s']

        options = self.neighbors(self.gx, self.gy)
        if not options: return

        back = (-self.dir[0], -self.dir[1])
        if self.rules['no_reverse']:
            non_back = [o for o in options if o[2] != back]
            if non_back: options = non_back

        px, py = game.pac.gx, game.pac.gy
        best = None
        best_score = -1e18

        # данные для анти-стека
        squad_dir = getattr(game, "squad_dir", (0,0))
        squad_center = getattr(game, "squad_center", (px,py))

        for nx, ny, d in options:
            score = 0.0
            score += random.uniform(-self.rules['jitter'], self.rules['jitter'])

            # --- общая анти-стек логика: штрафы за хвост и "горячие" клетки
            if self.rules.get('traffic_heat_on'):
                score -= self.rules['w_heat'] * game.traffic_heat[ny][nx]
            if self.rules.get('anti_tail'):
                tailers = self._tail_count(game, d, self.rules['tail_radius'])
                score -= self.rules['w_tail'] * tailers

            if self.mode == 'chase':
                # Squad-цель по BFS (если назначена)
                if self.rules.get('squad') and self.target_cell:
                    step = bfs_next_step_towards(self.maze, (self.gx,self.gy), self.target_cell)
                    if step and step == d:
                        score += self.rules['w_squad_path']

                # Ролевые боковые/осевые бонусы
                if self.rules.get('squad'):
                    side = self._side_sign(squad_center, squad_dir, (nx,ny))
                    if self.role == 'leader':
                        # лидер — ближе к оси: чем меньше |side|, тем лучше
                        score += self.rules['w_leader_centerline'] * (1.0 - min(1.0, abs(side)/2.0))
                    elif self.role == 'flankL':
                        score += self.rules['w_side'] * (1.0 if side > 0 else -0.5)
                    elif self.role == 'flankR':
                        score += self.rules['w_side'] * (1.0 if side < 0 else -0.5)
                    elif self.role == 'blocker':
                        # блокер — как есть (его ведёт целевая развилка)
                        pass

                    # анти-коллинеарность: не лидер — штраф, если идём строго по оси и впереди уже есть "паровоз"
                    if self.role != 'leader' and d == squad_dir:
                        col = self._tail_count(game, d, self.rules['collinear_radius'])
                        score -= self.rules['w_collinear'] * col

                # базовые эвр.
                if self.rules['chase_rule']:
                    ahead = (px + game.pac.dir[0]*self.rules['chase_ahead'],
                             py + game.pac.dir[1]*self.rules['chase_ahead'])
                    score -= self.rules['w_chase'] * manhattan((nx,ny), ahead)
                if self.rules['ambush']:
                    ahead2 = (px + game.pac.dir[0]*self.rules['ambush_ahead'],
                              py + game.pac.dir[1]*self.rules['ambush_ahead'])
                    score -= self.rules['w_ambush'] * manhattan((nx,ny), ahead2)
                if self.rules['scent_follow']:
                    score += self.rules['w_scent'] * game.pac_scent[ny][nx]
                if self.rules['separation']:
                    close = sum(1 for g in game.ghosts if g is not self and manhattan((nx,ny),(g.gx,g.gy))<=2)
                    score -= self.rules['w_sep'] * close
                if self.rules['momentum'] and d == self.dir:
                    score += self.rules['w_mom']

            elif self.mode == 'hunt':
                # активное следование по запаху
                score += self.rules['hunt_w_scent'] * game.pac_scent[ny][nx]
                if self.rules.get('scent_bfs'):
                    target, _ = self.local_scent_max(game, self.rules['scent_bfs_radius'])
                    step = bfs_next_step_towards(self.maze, (self.gx,self.gy), target)
                    if step and step == d:
                        score += self.rules['w_scent_bfs']
                if self.rules['momentum'] and d == self.dir:
                    score += self.rules['w_mom_patrol'] * 0.6
                if self.rules['separation_patrol']:
                    close = sum(1 for g in game.ghosts if g is not self and manhattan((nx,ny),(g.gx,g.gy))<=2)
                    score -= self.rules['w_sep_patrol'] * 0.7 * close

            else:  # patrol
                if self.rules['seek_scent_in_patrol']:
                    score += self.rules['w_seek'] * game.pac_scent[ny][nx]
                    if self.rules.get('scent_bfs'):
                        target, _ = self.local_scent_max(game, self.rules['scent_bfs_radius'])
                        step = bfs_next_step_towards(self.maze, (self.gx,self.gy), target)
                        if step and step == d:
                            score += 0.5 * self.rules['w_scent_bfs']
                if self.rules['avoid_scent']:
                    score -= self.rules['w_avoid'] * game.pac_scent[ny][nx]
                if self.rules['momentum'] and d == self.dir:
                    score += self.rules['w_mom_patrol']
                if self.rules['separation_patrol']:
                    close = sum(1 for g in game.ghosts if g is not self and manhattan((nx,ny),(g.gx,g.gy))<=2)
                    score -= self.rules['w_sep_patrol'] * close

            if score > best_score:
                best_score = score
                best = (nx,ny,d)

        if best:
            nx, ny, d = best
            self.begin_segment(d)
            # регистрируем трафик для штрафа "по горячему"
            if self.rules.get('traffic_heat_on'):
                game.register_traffic(nx, ny)

    def update(self, dt):
        self.advance(dt)

    def draw(self, surf):
        pygame.draw.circle(surf, self.color, (int(self.x), int(self.y)), TILE//2 - 2)
        ex = int(self.x + (self.dir[0]*4))
        ey = int(self.y + (self.dir[1]*4))
        pygame.draw.circle(surf, (250,250,250), (ex-3, ey-3), 3)
        pygame.draw.circle(surf, (250,250,250), (ex+3, ey-3), 3)
        pygame.draw.circle(surf, (40,40,80), (ex-3, ey-3), 1)
        pygame.draw.circle(surf, (40,40,80), (ex+3, ey-3), 1)

# ----------------------------
# Игра
# ----------------------------
class Game:
    def __init__(self, difficulty="Hard"):
        self.difficulty = difficulty
        self.reset()

    def build_rules(self, diff):
        if diff == "Easy":
            return {
                'vision_range': 9, 'vision_mode': 'rowcol', 'nearby_radius': 1,
                'chase_duration_s': 2.0, 'cooldown_s': 2.5,
                'leash_dist': 10, 'leash_drop_chance': 0.35,
                'decision_interval_s': 0.18, 'no_reverse': True, 'jitter': 0.25,
                'chase_rule': True, 'w_chase': 0.6, 'chase_ahead': 1,
                'ambush': False, 'w_ambush': 0.0, 'ambush_ahead': 0,
                'scent_follow': False, 'w_scent': 0.0,
                'seek_scent_in_patrol': False, 'w_seek': 0.0,
                'hunt_duration_s': 0.0, 'hunt_w_scent': 0.0,
                'scent_scan_radius': 0, 'scent_whiff_threshold': 1e9,
                'scent_bfs': False, 'w_scent_bfs': 0.0, 'scent_bfs_radius': 0,
                'separation': False, 'w_sep': 0.0,
                'momentum': True, 'w_mom': 0.2,
                'w_mom_patrol': 0.35, 'avoid_scent': True, 'w_avoid': 0.2,
                'separation_patrol': True, 'w_sep_patrol': 0.2,
                'patrol_away_bias': 0.02,
                # анти-стек выключен
                'traffic_heat_on': False, 'w_heat': 0.0, 'heat_lambda': 0.0,
                'anti_tail': False, 'w_tail': 0.0, 'tail_radius': 0,
                'w_collinear': 0.0, 'collinear_radius': 0,
                'w_leader_centerline': 0.0, 'w_side': 0.0,
                'squad': False, 'w_squad_path': 0.0,
                'assign_interval_s': 0.35, 'intercept_radius': 10, 'flank_offset': 3,
            }
        if diff == "Medium":
            return {
                'vision_range': 12, 'vision_mode': 'nearby', 'nearby_radius': 2,
                'chase_duration_s': 3.0, 'cooldown_s': 2.0,
                'leash_dist': 12, 'leash_drop_chance': 0.25,
                'decision_interval_s': 0.14, 'no_reverse': True, 'jitter': 0.18,
                'chase_rule': True, 'w_chase': 0.9, 'chase_ahead': 1,
                'ambush': True, 'w_ambush': 0.35, 'ambush_ahead': 3,
                'scent_follow': True,  'w_scent': 0.45,
                'seek_scent_in_patrol': False, 'w_seek': 0.0,
                'hunt_duration_s': 0.0, 'hunt_w_scent': 0.0,
                'scent_scan_radius': 0, 'scent_whiff_threshold': 1e9,
                'scent_bfs': False, 'w_scent_bfs': 0.0, 'scent_bfs_radius': 0,
                'separation': False, 'w_sep': 0.0,
                'momentum': True, 'w_mom': 0.25,
                'w_mom_patrol': 0.4, 'avoid_scent': True, 'w_avoid': 0.25,
                'separation_patrol': True, 'w_sep_patrol': 0.25,
                'patrol_away_bias': 0.03,
                'traffic_heat_on': False, 'w_heat': 0.0, 'heat_lambda': 0.0,
                'anti_tail': False, 'w_tail': 0.0, 'tail_radius': 0,
                'w_collinear': 0.0, 'collinear_radius': 0,
                'w_leader_centerline': 0.0, 'w_side': 0.0,
                'squad': False, 'w_squad_path': 0.0,
                'assign_interval_s': 0.35, 'intercept_radius': 10, 'flank_offset': 3,
            }
        # Hard — squad + scent hunt + анти-стек
        return {
            'vision_range': 14, 'vision_mode': 'nearby', 'nearby_radius': 3,
            'chase_duration_s': 4.0, 'cooldown_s': 1.6,
            'leash_dist': 14, 'leash_drop_chance': 0.18,
            'decision_interval_s': 0.10, 'no_reverse': True, 'jitter': 0.07,

            'chase_rule': True, 'w_chase': 1.2, 'chase_ahead': 1,
            'ambush': True, 'w_ambush': 0.6, 'ambush_ahead': 4,

            # след
            'scent_follow': True, 'w_scent': 1.0,
            'seek_scent_in_patrol': True, 'w_seek': 0.25,
            'hunt_duration_s': 3.5, 'hunt_w_scent': 1.6,
            'scent_scan_radius': 6, 'scent_whiff_threshold': 0.05,
            'scent_bfs': True, 'w_scent_bfs': 2.3, 'scent_bfs_radius': 7,

            'separation': True, 'w_sep': 0.9,
            'momentum': True, 'w_mom': 0.3,
            'w_mom_patrol': 0.45, 'avoid_scent': False, 'w_avoid': 0.0,
            'separation_patrol': True, 'w_sep_patrol': 0.3,
            'patrol_away_bias': 0.0,

            # анти-стек
            'traffic_heat_on': True, 'w_heat': 1.2, 'heat_lambda': 3.1,  # распад тепла ~exp(-λ*dt)
            'anti_tail': True, 'w_tail': 0.9, 'tail_radius': 3,
            'w_collinear': 0.6, 'collinear_radius': 4,
            'w_leader_centerline': 0.7, 'w_side': 0.75,

            # отряд
            'squad': True, 'w_squad_path': 2.5,
            'assign_interval_s': 0.35,
            'intercept_radius': 10,
            'flank_offset': 3,
        }

    def reset(self):
        self.maze = gen_maze(GRID_W, GRID_H, braid=True, braid_bias=0.75)
        self.dots = {(x,y) for y in range(GRID_H) for x in range(GRID_W) if self.maze[y][x]==1}
        self.pac_scent = [[0.0]*GRID_W for _ in range(GRID_H)]
        self.traffic_heat = [[0.0]*GRID_W for _ in range(GRID_H)]  # поле "трафика"
        self.pac = Pacman(self.maze)

        rules = self.build_rules(self.difficulty)
        spawns=[]
        for y in range(GRID_H//2-4, GRID_H//2+5):
            for x in range(GRID_W//2-4, GRID_W//2+5):
                if 0<=x<GRID_W and 0<=y<GRID_H and self.maze[y][x]==1 and (x,y)!=(self.pac.gx,self.pac.gy):
                    spawns.append((x,y))
        random.shuffle(spawns)

        self.ghosts=[]
        for i in range(4):
            gx, gy = spawns[i] if i < len(spawns) else (self.pac.gx+i%2*2, self.pac.gy+i//2*2)
            g = Ghost(self.maze, gx, gy, GHOST_COLORS[i%len(GHOST_COLORS)], rules)
            self.ghosts.append(g)

        self.game_over = False
        self._assign_timer = 0.0
        self.squad_center = (self.pac.gx, self.pac.gy)
        self.squad_dir = (1,0)

    def set_difficulty(self, diff):
        self.difficulty = diff
        rules = self.build_rules(diff)
        for g in self.ghosts:
            g.rules = rules
            g.role = None
            g.target_cell = None

    # ---------- Scent-поле ----------
    def update_scent(self, dt):
        decay = math.exp(-SCENT_DECAY_LAMBDA * dt)
        spread = SCENT_SPREAD_FRACTION
        new = [[0.0]*GRID_W for _ in range(GRID_H)]
        for y in range(GRID_H):
            for x in range(GRID_W):
                if self.maze[y][x]==0: 
                    continue
                val = self.pac_scent[y][x] * decay
                share = val * spread
                keep = val - share
                new[y][x] += keep
                for dx,dy in DIRS:
                    nx, ny = x+dx, y+dy
                    if 0<=nx<GRID_W and 0<=ny<GRID_H and self.maze[ny][nx]==1:
                        new[ny][nx] += share/4.0
        new[self.pac.gy][self.pac.gx] += SCENT_DEPOSIT_PER_SEC * dt
        self.pac_scent = new

    # ---------- Traffic Heat ----------
    def update_traffic_heat(self, dt):
        if not self.ghosts or not self.ghosts[0].rules.get('traffic_heat_on'):
            return
        lam = self.ghosts[0].rules['heat_lambda']
        decay = math.exp(-lam * dt)
        for y in range(GRID_H):
            row = self.traffic_heat[y]
            for x in range(GRID_W):
                row[x] *= decay

    def register_traffic(self, x, y):
        if 0<=x<GRID_W and 0<=y<GRID_H and self.maze[y][x]==1:
            self.traffic_heat[y][x] += 1.0

    # ---------- Оценка положения Пакмена по запаху ----------
    def _estimate_pac_from_scent(self):
        best = None
        bestv = -1.0
        for y in range(GRID_H):
            for x in range(GRID_W):
                if self.maze[y][x]==1:
                    v = self.pac_scent[y][x]
                    if v > bestv:
                        bestv = v
                        best = (x,y)
        if not best:
            return (self.pac.gx, self.pac.gy), (1,0)
        x,y = best
        def S(xx,yy):
            if 0<=xx<GRID_W and 0<=yy<GRID_H: return self.pac_scent[yy][xx]
            return 0.0
        grads = {
            (1,0):  S(x+1,y) - S(x,y),
            (-1,0): S(x-1,y) - S(x,y),
            (0,1):  S(x,y+1) - S(x,y),
            (0,-1): S(x,y-1) - S(x,y),
        }
        pd = max(grads.items(), key=lambda kv: kv[1])[0]
        if grads[pd] <= 0.0:
            pd = random.choice(DIRS)
        return best, pd

    # ---------- Поиск выходов для блокера ----------
    def _compute_pac_exits(self, center, pd):
        px, py = center
        exits = set()
        for dx,dy in DIRS:
            nx, ny = px+dx, py+dy
            if not (0<=nx<GRID_W and 0<=ny<GRID_H and self.maze[ny][nx]==1):
                continue
            steps = 1
            cx, cy = nx, ny
            prev = (px,py)
            while steps < self.ghosts[0].rules['intercept_radius']:
                if is_junction(self.maze, cx, cy):
                    exits.add((cx,cy)); break
                nexts = neighbors_passable(self.maze, cx, cy)
                if len(nexts) <= 1: break
                candidates = [p for p in nexts if p != prev]
                if not candidates: break
                nx2, ny2 = candidates[0]
                prev = (cx,cy)
                cx, cy = nx2, ny2
                steps += 1
        return list(exits)

    def _clamp_passable(self, cell):
        x,y = cell
        x = max(0, min(GRID_W-1, x))
        y = max(0, min(GRID_H-1, y))
        if self.maze[y][x]==1:
            return (x,y)
        neigh = neighbors_passable(self.maze, x, y)
        return random.choice(neigh) if neigh else (x,y)

    # ---------- Координация отряда (Hard) ----------
    def _squad_assign(self):
        rules = self.ghosts[0].rules
        any_chase = any(g.mode == 'chase' for g in self.ghosts)
        if any_chase:
            center = (self.pac.gx, self.pac.gy)
            pd = self.pac.dir if self.pac.dir != (0,0) else random.choice(DIRS)
        else:
            center, pd = self._estimate_pac_from_scent()

        self.squad_center = center
        self.squad_dir = pd

        ghosts = sorted(self.ghosts, key=lambda g: manhattan((g.gx,g.gy), center))
        if not ghosts: return
        leader = ghosts[0]
        flankers = ghosts[1:3] if len(ghosts)>=3 else ghosts[1:]
        blocker = ghosts[3] if len(ghosts)>=4 else None

        px, py = center
        ahead = (px + pd[0]*4, py + pd[1]*4)
        ldx, ldy, rdx, rdy = PERP[pd]
        flankL = (ahead[0] + ldx*rules['flank_offset'], ahead[1] + ldy*rules['flank_offset'])
        flankR = (ahead[0] + rdx*rules['flank_offset'], ahead[1] + rdy*rules['flank_offset'])
        ahead  = self._clamp_passable(ahead)
        flankL = self._clamp_passable(flankL)
        flankR = self._clamp_passable(flankR)

        exits = self._compute_pac_exits(center, pd)
        if not exits: exits = [ahead]

        used=set()
        leader.role='leader'; leader.target_cell=ahead; used.add(ahead)
        if flankers:
            t1 = flankL if flankL not in used else flankR
            flankers[0].role='flankL'; flankers[0].target_cell=t1; used.add(t1)
        if len(flankers)>1:
            t2 = flankR if flankR not in used else ahead
            flankers[1].role='flankR'; flankers[1].target_cell=t2; used.add(t2)
        if blocker:
            bx,by = blocker.gx, blocker.gy
            exits_sorted = sorted(exits, key=lambda c: manhattan((bx,by), c))
            pick = None
            for cand in exits_sorted:
                if cand not in used: pick=cand; break
            if pick is None: pick = exits_sorted[0]
            blocker.role='blocker'; blocker.target_cell=pick

    def eat_dot(self):
        self.dots.discard((self.pac.gx, self.pac.gy))

    def update(self, dt):
        if self.game_over: return

        self.pac.update(dt)
        self.eat_dot()

        for g in self.ghosts:
            g.update_mode(self, dt)

        if self.ghosts and self.ghosts[0].rules.get('squad'):
            self._assign_timer -= dt
            if self._assign_timer <= 0.0:
                self._squad_assign()
                self._assign_timer = self.ghosts[0].rules['assign_interval_s']

        for g in self.ghosts:
            g.choose_dir(self)
        for g in self.ghosts:
            g.update(dt)

        self.update_scent(dt)
        self.update_traffic_heat(dt)

        for g in self.ghosts:
            if manhattan((g.gx,g.gy), (self.pac.gx,self.pac.gy)) == 0:
                self.game_over = True
                break

    def draw(self, surf, show_scent=False):
        surf.fill(PATH)
        if show_scent:
            for y in range(GRID_H):
                for x in range(GRID_W):
                    if self.maze[y][x]==1:
                        s = self.pac_scent[y][x]
                        c = max(0, min(80, int(s*12)))
                        if c>0:
                            pygame.draw.rect(surf, (c,c,c), (x*TILE, y*TILE, TILE, TILE))
        for y in range(GRID_H):
            for x in range(GRID_W):
                if self.maze[y][x]==0:
                    pygame.draw.rect(surf, WALL, (x*TILE, y*TILE, TILE, TILE))
        for (x,y) in self.dots:
            cx, cy = x*TILE + TILE//2, y*TILE + TILE//2
            pygame.draw.circle(surf, DOT_COLOR, (cx, cy), 3)

        self.pac.draw(surf)
        for g in self.ghosts:
            g.draw(surf)

        font = pygame.font.SysFont(None, 22)
        t = font.render(f"Difficulty: {self.difficulty}   1/2/3  |  R  |  Tab scent  |  Esc", True, TEXT)
        surf.blit(t, (8, 6))
        if self.game_over:
            big = pygame.font.SysFont(None, 56)
            msg = big.render("GAME OVER — R to restart", True, (255,120,120))
            surf.blit(msg, (SCREEN_W//2 - msg.get_width()//2, SCREEN_H//2 - msg.get_height()//2))

# ----------------------------
# Main
# ----------------------------
def main():
    pygame.init()
    screen = pygame.display.set_mode((SCREEN_W, SCREEN_H))
    pygame.display.set_caption("Pacman — Hard: Squad + Scent + Anti-Stack")
    clock = pygame.time.Clock()

    game = Game(difficulty="Hard")
    show_scent = False

    while True:
        ms = clock.tick(TARGET_FPS)
        dt = ms / 1000.0

        events = pygame.event.get()
        keys = pygame.key.get_pressed()
        for e in events:
            if e.type == pygame.QUIT:
                pygame.quit(); sys.exit(0)
            if e.type == pygame.KEYDOWN:
                if e.key == pygame.K_ESCAPE: pygame.quit(); sys.exit(0)
                if e.key == pygame.K_r: game.reset()
                if e.key == pygame.K_1: game.set_difficulty("Easy")
                if e.key == pygame.K_2: game.set_difficulty("Medium")
                if e.key == pygame.K_3: game.set_difficulty("Hard")
                if e.key == pygame.K_TAB: show_scent = not show_scent

        game.pac.handle_input(events, keys)
        game.update(dt)
        game.draw(screen, show_scent=show_scent)
        pygame.display.flip()

if __name__ == "__main__":
    main()
