import Trial
open Binary
namespace Division
set_option linter.unusedVariables false
variable {N T G R O x y t a b : Int}

theorem liftScale (s : Scale N T G R O) :
    Scale N (T*G) (G*G) (G*R) (R*R) := by
  have e : R*G = G*R := Int.mul_comm ..
  have m : 8*(G*R) ∣ R*R := by rw [←Int.mul_assoc]; exact factor s.du
  refine ⟨s.n,s.bits,s.pt.mul s.pg,s.pg.mul s.pg,s.pg.mul s.pu,s.pu.mul s.pu,
    by rw [←Int.mul_assoc,s.tg],by rw [←Int.mul_assoc,s.gu,e],
    by rw [←Int.mul_assoc,s.gu],?_,?_,m,?_⟩
  · rw [←Int.mul_assoc]; exact factor s.dg
  · rw [←Int.mul_assoc,←e]; exact factor s.du
  · intro h; rw [←Int.mul_assoc,←e]; exact factor (s.big h)

structure Input (N G R x a : Int) : Prop where
  lo : R ≤ x
  hi : x ≤ 2*R-2*G
  gr : 2*G ∣ x
  low : mag a ≤ G
  fmt : Word N a
  valid : rn N (x+a) = x
  sum : 2*R-G ≤ 2*(x+a)

theorem input (s : Scale N T G R O) (xl : R ≤ x) (xu : x < 2*R)
    (v : valid N x a) : Input N G R x a := by
  have z := s.sizes
  have d := v.1.grid s.n s.pg.twice (by rw [scale_mul 2 s.gu,posmag (by omega : 0 ≤ x)]; omega)
  have dx := Int.le_of_dvd (show 0 < 2*R-x by omega)
    (Int.dvd_sub (dm (dc (by decide : (2:Int) ∣ 8) s.du) 2) d)
  have j := low s.n s.pg.twice (scale_mul 2 s.gu) v.2.2 (by unfold mag; omega)
  refine ⟨xl,by omega,d,by omega,v.2.1,v.2.2,?_⟩
  by_cases h : x+a ≥ R
  · omega
  have k := (bound s.n s.pg s.gu (x:=x+a) (by have := bounds a; unfold mag; omega)).1
  rw [v.2.2] at k; have := bounds (x+a-x); omega

theorem Trial.low (s : Scale N T G R O) (j : Trial G R x y t)
    (v : Input N G R y b) :
    mag (b*t) ≤ G*t ∧ mag (rn N (b*t)) ≤ G*t := by
  have u := j.range
  have z := s.sizes
  have g := rng v.low
  have l := Int.mul_le_mul_of_nonneg_right g.1 (show 0 ≤ t by omega)
  have h := Int.mul_le_mul_of_nonneg_right g.2 (show 0 ≤ t by omega)
  rw [Int.neg_mul] at l
  have i : mag (b*t) ≤ G*t := by unfold mag; omega
  have w : Word N (G*t) := by
    by_cases m : t ≤ R
    · refine ⟨_,s.pg.mul s.pg,?_,?_⟩
      · rw [Int.mul_comm G t]; exact factor j.grid
      · rw [←Int.mul_assoc, s.gu, Int.mul_comm R G, posmag (by omega : 0 ≤ G*t)]
        exact Int.mul_le_mul_of_nonneg_left m (by omega)
    · have dt := (j.full (by by_cases r : x < y; have := j.half r; omega; omega)).2
      refine ⟨_,(s.pg.mul s.pg).twice,?_,?_⟩
      · rw [←Int.mul_assoc,Int.mul_comm G t]; exact factor dt
      · rw [Int.mul_left_comm N 2, ←Int.mul_assoc N, s.gu,Int.mul_comm R G,
          posmag (by omega : 0 ≤ G*t),Int.mul_left_comm 2 G]
        exact Int.mul_le_mul_of_nonneg_left u.2 (by omega)
  rw [mag_rn s.n]
  exact ⟨i,rn_le s.n w i⟩

theorem mulGrid {a b c d : Int} (u : a ∣ b) (v : c ∣ d) : a*c ∣ b*d :=
  Int.dvd_trans (factor (c:=c) u) (by rw [Int.mul_comm b c,Int.mul_comm b d]; exact factor v)

theorem connected (s : Scale N T G R O) (n : 16 ≤ N)
    (i : Input N G R x a) (j : Input N G R y b) :
    let q := run false N R x a y b
    Trial G R x y q.t ∧
    ProductData N (G*G) (G*R) (R*R) (x*R) (y*q.t) (b*q.t) q.v q.h q.l := by
  let q := run false N R x a y b
  have tr : Trial G R x y q.t := trial s i.lo i.hi j.lo j.hi j.gr rfl
  have z := s.large n
  have lr := Int.le_of_lt s.pu.pos
  have lg := Int.le_of_lt s.pg.pos
  have yu := j.hi
  have g := Int.mul_le_mul_of_nonneg_left (show y ≤ 2*R by omega) lg
  rw [Int.mul_left_comm] at g
  have e := tr.error
  rw [Int.mul_comm y G] at e
  have b' := tr.low s j
  have u := Int.mul_le_mul_of_nonneg_left tr.range.2 lg
  rw [Int.mul_left_comm] at u
  have l := Int.mul_le_mul_of_nonneg_left tr.sum lg
  rw [Int.mul_add,Int.mul_sub,Int.mul_left_comm G 3, Int.mul_left_comm G 2] at l
  have xu := Int.mul_le_mul_of_nonneg_right i.hi lr
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2 G] at xu
  have m : 2*(G*G) ∣ y*q.t := by rw [←Int.mul_assoc]; exact mulGrid j.gr tr.grid
  have r : mag (y*q.t+q.v-x*R) ≤ 3*(G*R)-2*(G*G) := by
    have ve : mag q.v ≤ G*q.t := b'.2
    have := rng ve; have := rng e; unfold mag; omega
  exact ⟨tr,product (liftScale s) n (Int.mul_le_mul_of_nonneg_right i.lo lr)
    xu (Int.le_of_lt tr.below) (Int.le_trans e g) m (Int.le_trans b'.1 u) rfl r
    (c:=q.c) (e:=q.e) (t:=q.s) (f:=q.f) rfl rfl rfl rfl⟩

theorem exactPi (s : Scale N T G R O) (n : 16 ≤ N)
    (i : Input N G R x a) (j : Input N G R y b) :
    let q := run false N R x a y b
    q.pi = x*R-q.h ∧ G*R ∣ q.pi ∧ mag q.pi ≤ 3*(G*R) := by
  let q := run false N R x a y b
  have d := (connected s n i j).2
  have z := (liftScale s).large n
  have g : G*R ∣ x*R-q.h := Int.dvd_sub (factor (base i.gr)) d.grid
  have r : mag (q.h+q.l-x*R) ≤ 3*(G*R)-(G*G) := d.rough
  have l : mag q.l ≤ G*R := d.low
  have m : mag (x*R-q.h) ≤ 3*(G*R) := by
    have := rng r; have := rng l
    have t := absD g
    have := bounds (x*R-q.h)
    by_cases k : 3*(G*R) < mag (x*R-q.h)
    · have := Int.le_of_dvd (show 0 < mag (x*R-q.h)-3*(G*R) by omega)
        (Int.dvd_sub t (times (G*R) 3)); omega
    omega
  have w : Word N (x*R-q.h) := ⟨_,s.pg.mul s.pu,g,by rw [(liftScale s).uo]; omega⟩
  change rn N (x*R-q.h) = _ ∧ G*R ∣ rn N (x*R-q.h) ∧ mag (rn N (x*R-q.h)) ≤ _
  rw [w.fix s.n]
  exact ⟨rfl,g,m⟩

theorem equal (s : Scale N T G R O) (n : 16 ≤ N)
    (xl : R ≤ x) (xu : x < 2*R) (yl : R ≤ y) (yu : y < 2*R)
    (vx : valid N x a) (vy : valid N y b) :
    run true N R x a y b = run false N R x a y b :=
  same s.n (exactPi s n (input s xl xu vx) (input s yl yu vy)).1

#print axioms connected
#print axioms equal
end Division
