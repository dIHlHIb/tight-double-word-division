import Above
namespace Division
open Binary
set_option linter.unusedVariables false
variable {N T G R O x a y b : Int} {q : Trace}

theorem Facts.below (f : Facts N T G R O x a y b q) (xy : x < y) :
    Safe G R x a y b q := by
  have z := f.s.large f.n
  have g := f.s.pg.pos
  have r := f.s.pu.pos
  have yl := f.j.lo; have yu := f.j.hi; have xl := f.i.lo
  have yp : 0 < y := by omega
  have d2 := dc (by decide : (2:Int) ∣ 8) f.s.du
  have ht := f.tr.half xy
  have e : 2*mag (x*R-y*q.t) ≤ y*G := ht.2
  have pc := f.pc
  have mg := belowMargin (y:=y) g z.2.2.1 yl (by omega) f.i.sum
    (i:=7) (k:=4*R+y+8*G) (.inl ⟨rfl,rfl⟩)
  have dt := (f.budget e).2.1
  by_cases ord : Ordinary G R a (b*q.t)
  · have ef := f.dep ord
    by_cases u : mag q.delta ≤ 2*G*y
    · have v := f.ht u
      have v1 : costH R y q ≤ 1*y*(G*G) := by rw [Int.one_mul]; exact v
      exact f.ok (i:=7) (by omega) v1
        (Int.le_trans dt (scaleSum (by omega) (by omega : 2*R+y+2*q.t+8*G ≤ 4*R+y+8*G))) mg
    have k : 2*y ≤ 3*R := by
      rw [Int.mul_assoc,Int.mul_comm G y] at u
      have := Int.le_of_mul_le_mul_right (show 4*y*G ≤ (2*R+y+2*q.t+8*G)*G by
        rw [Int.mul_assoc]; omega) g
      omega
    have l : (x=R ∧ R < x+a ∧ 2*(x+a) ≥ 2*R+G) ∨ (R+2*G ≤ x ∧ x-G ≤ x+a) := by
      by_cases j : x=R
      · have := f.i.sum; have := ord.1; have := bounds a; left; omega
      have := Int.le_of_dvd (show 0 < x-R by omega) (Int.dvd_sub f.i.gr d2)
      have := rng f.i.low
      right; omega
    have t' : 2*(q.t*y-x*R) ≤ G*y := by
      rw [Int.mul_comm q.t,Int.mul_comm G]; have := bounds (x*R-y*q.t); omega
    exact f.ok (i:=7) (by omega) f.hc dt (belowHard g z.2.2.1 yl k xl l t')
  have small := (f.budget e).2.2 ord
  have m : 2*mag q.delta ≤ (3*R+y+8*G)*G := by
    cases small with
    | inl v => exact Int.le_trans v.2 (scaleSum (by omega) (by omega))
    | inr v => exact v.2
  have goal : mag q.delta ≤ 2*G*y := by
    by_cases k : 3*R+8*G ≤ 3*y
    · have w := Int.le_trans m (scaleSum (Int.le_of_lt g) (by omega : 3*R+y+8*G ≤ 4*y))
      rw [Int.mul_assoc,Int.mul_comm y G] at w; rw [Int.mul_assoc]; omega
    have i := Int.le_of_dvd (show 0 < y-x by omega) (Int.dvd_sub f.j.gr f.i.gr)
    have l := Binary.small (Int.dvd_sub f.i.gr d2) (by omega) (by omega)
    have j := Binary.small (Int.dvd_sub (Int.dvd_sub f.j.gr d2) (Int.dvd_refl (2*G))) (by omega) (by omega)
    have tx := (trialCell f.s xl (by omega) yl (by omega)
        (show divide N (x*R) y = q.t by rw [f.runEq]; rfl)).1 xy
    have xp : x=R := by omega
    have yq : y=R+2*G := by omega
    have eq : x*R-(R-2*G)*y=4*(G*G) := by rw [xp,yq]; (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
            Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
            Int.mul_left_comm, Int.mul_comm] at * <;>
          (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
            Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
            Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
            Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
            Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
            Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
            Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
            Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
            Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
            Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
            Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
            Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
            Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
            Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
            Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
            Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
            Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
            Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
            Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
            Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
            Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
    have w := Int.mul_pos g g
    have h := Int.mul_le_mul_of_nonneg_left (show 16*G ≤ y by omega) (Int.le_of_lt g)
    rw [Int.mul_left_comm] at h
    have ts := tx.unique (Int.mul_pos g yp) (show Cell (G*y) (x*R) ((R-2*G)*y) from
      ⟨factor (Int.dvd_sub (base f.s.du) (times ..)),.inl (by rw [eq,posmag (by omega : 0 ≤ 4*(G*G))]; omega)⟩)
    have te := Int.eq_of_mul_eq_mul_right (by omega : y ≠ 0) ts
    have exact' : 2*mag (x*R-y*q.t) ≤ 8*G*G := by
      rw [te,Int.mul_comm y,eq,posmag (by omega : 0 ≤ 4*(G*G)),Int.mul_assoc]; omega
    have bnd := (f.budget exact').2.2 ord
    have u : 2*mag q.delta ≤ (4*y)*G := by
      cases bnd with
      | inl b' => exact Int.le_trans b'.2 (scaleSum (by omega) (by omega))
      | inr b' => exact Int.le_trans b'.2 (scaleSum (by omega) (by omega))
    rw [Int.mul_assoc,Int.mul_comm y G] at u; rw [Int.mul_assoc]; omega
  have v := f.ht goal; have v1 : costH R y q ≤ 1*y*(G*G) := by rw [Int.one_mul]; exact v
  exact f.ok (i:=9) (by have := f.fc; omega) v1 m
    (belowMargin g z.2.2.1 yl (by omega) f.i.sum (.inr ⟨rfl,rfl⟩))

theorem upper : Upper := by
  intro p k h
  have s := scales p k (by omega)
  have n : 16 ≤ radix p := radix_ge (k:=4) h
  dsimp only
  rw [Int.mul_assoc]
  intro x a y b l u l' u' vx vy _
  have i := input s l u vx
  have j := input s l' u' vy
  have f := facts s n i j
  refine ⟨equal s n l u l' u' vx vy,conclude s l i.low ?_⟩
  by_cases t : y ≤ x
  · exact f.above t
  · exact f.below (by omega)
#print axioms upper
end Division
