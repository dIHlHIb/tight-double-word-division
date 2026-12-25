import Multiply
namespace Division
open Binary
set_option linter.unusedVariables false
variable {N T G R O x y t a b : Int}

theorem gapDiv {D d u : Int} (n : 0 < D) (p : Pow d) (l : D*d ≤ 2*u) (h : u < D*d) :
    step D u = d := by
  have j := Int.mul_pos n p.pos
  obtain ⟨q,a,b⟩ := spacing n (by omega : 0 ≤ u)
  have t := q.pos; have v := p.pos
  apply Int.dvd_antisymm (by omega) (by omega)
  · cases q.cases p with
    | inl i => exact i
    | inr i =>
      have k := Int.le_of_dvd t i
      have := Int.mul_le_mul_of_nonneg_left k (Int.le_of_lt n)
      rw [Int.mul_left_comm] at this; omega
  · cases p.cases q with
    | inl i => exact i
    | inr i =>
      have := Int.mul_le_mul_of_nonneg_left (Int.le_of_dvd v i) (Int.le_of_lt n)
      rw [Int.mul_left_comm] at this; omega

theorem cancelGrid {D y x : Int} (p : 0 < y) (h : D*y ∣ x*y) : D ∣ x := by
  obtain ⟨k,h⟩ := h
  rw [Int.mul_right_comm] at h
  exact ⟨k, Int.eq_of_mul_eq_mul_right (by omega : y ≠ 0) h⟩

theorem trialCell (s : Scale N T G R O) (xl : R ≤ x) (xu : x < 2*R)
    (yl : R ≤ y) (yu : y < 2*R) (rt : divide N (x*R) y = t) :
    (x < y → Cell (G*y) (x*R) (t*y)) ∧ (y ≤ x → Cell (2*G*y) (x*R) (t*y)) := by
  have z := s.sizes
  have a : 0 < y := by omega
  have i := Int.mul_pos (show 0 < x by omega) s.pu.pos
  have j := Int.mul_pos s.n.pos a
  have g := (divide_cell (x:=x*R) s.n a).2.2.2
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

structure Trial (G R x y t : Int) : Prop where
  range : R ≤ 2*t ∧ t ≤ 2*R
  grid : G ∣ t
  error : mag (x*R-y*t) ≤ y*G
  below : y*t < 2*(R*R)
  sum : y+t ≤ 3*R-2*G
  half : x < y → t ≤ R ∧ 2*mag (x*R-y*t) ≤ y*G
  full : y ≤ x → R ≤ t ∧ 2*G ∣ t

theorem trial (s : Scale N T G R O) (xl : R ≤ x) (xu : x ≤ 2*R-2*G)
    (yl : R ≤ y) (yu : y ≤ 2*R-2*G) (dy : 2*G ∣ y)
    (rt : divide N (x*R) y = t) : Trial G R x y t := by
  have z := s.sizes
  have yp : 0 < y := by omega
  have r := s.pu.pos
  have g := s.pg.pos
  have c := trialCell s xl (by omega) yl (by omega) rt
  have d := dc (by decide : (2:Int) ∣ 8) s.du
  have gy := Int.mul_pos g yp
  have split : (x < y ∧ G ∣ t ∧ t ≤ R ∧ 2*mag (x*R-y*t) ≤ y*G) ∨
      (y ≤ x ∧ 2*G ∣ t ∧ R ≤ t ∧ mag (x*R-y*t) ≤ y*G) := by
    by_cases h : x < y
    · have f := c.1 h
      have m := quant_le f (factor (c:=y) (base s.du)) (by
        rw [Int.mul_comm R y]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
      have := Int.le_of_mul_le_mul_right m yp
      have b := f.2
      rw [Int.mul_comm t y,Int.mul_comm G y] at b
      exact .inl ⟨h,cancelGrid yp f.1,by omega,by omega⟩
    · have f := c.2 (by omega)
      have m := quant_ge f (factor (c:=y) d) (by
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
end Division
