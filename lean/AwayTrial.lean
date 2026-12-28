import AwayFast
namespace Division.Away
open Binary
variable {N T G R O x y t a b : Int}
theorem trialGrid (s : Scale N T G R O) (xl : R ≤ x) (xu : x < 2*R)
    (yl : R ≤ y) (yu : y < 2*R) (rt : div N (x*R) y = t) :
    (x < y → Grid (G*y) (x*R) (t*y)) ∧ (y ≤ x → Grid (2*G*y) (x*R) (t*y)) := by
  have z := s.sizes
  have a : 0 < y := by omega
  have i := Int.mul_pos (show 0 < x by omega) s.pu.pos
  have j := Int.mul_pos s.n.pos a
  have g := (div_grid (x:=x*R) s.n a).2.2.2
  rw [posmag (Int.le_of_lt i),rt] at g
  have r : N*y*G = y*R := by rw [Int.mul_comm N y,Int.mul_assoc,s.gu]
  constructor
  · intro h
    have b := Int.mul_le_mul_of_nonneg_right (show y ≤ 2*x by omega) (Int.le_of_lt s.pu.pos)
    have u := Int.mul_lt_mul_of_pos_right h s.pu.pos
    rw [Int.mul_assoc] at b
    rw [gapDiv j s.pg (by rw [r]; omega : N*y*G ≤ 2*(x*R)) (by omega)] at g
    exact g
  · intro h
    have b := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pu.pos)
    have u := Int.mul_lt_mul_of_pos_right (show x < 2*y by omega) s.pu.pos
    rw [Int.mul_assoc] at u
    have f : N*y*(2*G) = 2*(y*R) := by rw [Int.mul_left_comm, r]
    rw [gapDiv j s.pg.twice (by omega : N*y*(2*G) ≤ 2*(x*R)) (by omega)] at g
    exact g

theorem trial (s : Scale N T G R O) (xl : R ≤ x) (xu : x ≤ 2*R-2*G)
    (yl : R ≤ y) (yu : y ≤ 2*R-2*G) (dy : 2*G ∣ y)
    (rt : div N (x*R) y = t) : Trial G R x y t := by
  have z := s.sizes
  have yp : 0 < y := by omega
  have r := s.pu.pos
  have g := s.pg.pos
  have c := trialGrid s xl (by omega) yl (by omega) rt
  have d := dc (by decide : (2:Int) ∣ 8) s.du
  have gy := Int.mul_pos g yp
  have split : (x < y ∧ G ∣ t ∧ t ≤ R ∧ 2*mag (x*R-y*t) ≤ y*G) ∨
      (y ≤ x ∧ 2*G ∣ t ∧ R ≤ t ∧ mag (x*R-y*t) ≤ y*G) := by
    by_cases h : x < y
    · have f := c.1 h
      have m := grid_le f (factor (c:=y) (base s.du)) (by
        rw [Int.mul_comm R y]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
      have := Int.le_of_mul_le_mul_right m yp
      have b := f.2
      rw [Int.mul_comm t y,Int.mul_comm G y] at b
      exact .inl ⟨h,cancelGrid yp f.1,by omega,by omega⟩
    · have f := c.2 (by omega)
      have m := grid_ge f (factor (c:=y) d) (by
        rw [Int.mul_comm R y]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
      have := Int.le_of_mul_le_mul_right m yp
      have b := f.2
      rw [Int.mul_comm t y,Int.mul_assoc,Int.mul_comm G y] at b
      exact .inr ⟨by omega,cancelGrid yp f.1,by omega,by omega⟩
  have gy' := Int.mul_lt_mul_of_pos_right (show y < 2*R by omega) g
  rw [Int.mul_assoc] at gy'
  have e : mag (x*R-y*t) ≤ y*G := by have := Int.mul_pos yp g; omega
  have er := rng e
  have xr := Int.mul_le_mul_of_nonneg_right xu (Int.le_of_lt r)
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2 G,Int.mul_comm G R] at xr
  have bound : y*t < 2*(R*R) := by omega
  have dt : G ∣ t := by
    cases split with
    | inl u => exact u.2.1
    | inr u => exact base u.2.1
  have l : R ≤ 2*t := by
    have f := Int.mul_le_mul_of_nonneg_right xl (Int.le_of_lt r)
    by_cases h : 2*t < R
    · have d2 := Int.le_of_dvd (show 0 < R-2*t by omega) (Int.dvd_sub d (factor (c:=2) dt |> fun i => by
        rw [Int.mul_comm G 2,Int.mul_comm t 2] at i; exact i))
      have j := Int.mul_le_mul_of_nonneg_left (show 2*t ≤ R-2*G by omega) (Int.le_of_lt yp)
      have k := Int.mul_lt_mul_of_pos_right (show y < 2*R by omega) r
      rw [Int.mul_sub,Int.mul_left_comm y 2 t,Int.mul_left_comm y 2 G] at j
      rw [Int.mul_assoc] at k; omega
    omega
  have u : y+t ≤ 3*R-2*G := by
    by_cases h : x < y
    · omega
    have w := Int.mul_nonneg (show 0 ≤ y-R by omega) (show 0 ≤ t-R by omega)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm y R] at w
    have b : y+t < 3*R := by
      by_cases j : 3*R ≤ y+t
      · have i := Int.mul_le_mul_of_nonneg_left j (Int.le_of_lt r)
        rw [Int.mul_add,Int.mul_left_comm R 3] at i; omega
      omega
    have td := (split.resolve_left (by rintro ⟨a,_⟩; omega)).2.1
    have := Int.le_of_dvd (show 0 < 3*R-(y+t) by omega) (Int.dvd_sub (dm d 3) (Int.dvd_add dy td))
    omega
  refine ⟨⟨l,by omega⟩,dt,e,bound,u,by intro; omega,?_⟩
  intro j
  have a := split.resolve_left (by rintro ⟨a,_⟩; omega)
  exact ⟨a.2.2.1,a.2.1⟩
#print axioms trial
structure Input (N G R x a : Int) : Prop where
  lo : R ≤ x
  hi : x ≤ 2*R-2*G
  gr : 2*G ∣ x
  low : mag a ≤ G
  fmt : Word N a
  valid : near N (x+a) = x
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

theorem trialLow (s : Scale N T G R O) (j : Trial G R x y t)
    (v : Input N G R y b) :
    mag (b*t) ≤ G*t ∧ mag (near N (b*t)) ≤ G*t := by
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
  rw [mag_near s.n]
  exact ⟨i,near_le s.n w i⟩

end Division.Away
