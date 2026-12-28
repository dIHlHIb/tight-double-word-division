import AwayEstimate
namespace Division.Away
open Binary
set_option maxHeartbeats 550000
variable {N T G R O x a y b : Int} {q : Trace}

theorem Details.above (f : Details N T G R O x a y b q) (xy : y < x) :
    Short.Good false G R x a y b q := by
  have z := f.s.large f.n
  have g := f.s.pg.pos; have r := f.s.pu.pos
  have gr := Int.le_of_lt g; have rr := Int.le_of_lt r
  have j := f.j.lo
  have i := rng f.i.low
  have gap := Int.le_of_dvd (show 0 < x-y by omega) (Int.dvd_sub f.i.gr f.j.gr)
  by_cases unit : y=R
  · have u := f.unit unit
    have d : 2*mag q.delta ≤ 6*R*G := by rw [Int.mul_assoc,Int.mul_comm R G]; omega
    exact f.ok f.pc f.high d (by rw [unit]; exact Short.unitSide g r (by omega))
  have y2 := Int.le_of_dvd (show 0 < y-R by omega)
    (Int.dvd_sub f.j.gr (dc (by decide : (2:Int) ∣ 8) f.s.du))
  have x4 : R+4*G ≤ x := by omega
  have tx := Int.mul_le_mul_of_nonneg_left f.tx gr
  have e := f.tr.error; have de := f.delta
  rw [Int.mul_comm G x] at tx
  have al := scaleSum rr f.i.low
  rw [Int.mul_comm G R] at al
  have d : 2*mag q.delta ≤ (2*y+2*x+2*R+8*G)*G := by
    have := f.joint
    simp only [Int.add_mul,Int.mul_assoc] at de ⊢
    omega
  exact f.ok f.pc f.high d (Short.upperSide g z.2.2.1 j xy (by omega) x4
    (.inl (by simp only [Short.smallCost,Bool.false_eq_true,if_false]; omega)) (by omega))

theorem Details.below (f : Details N T G R O x a y b q) (xy : x ≤ y) :
    Short.Good false G R x a y b q := by
  have z := f.s.large f.n
  have g := f.s.pg.pos; have r := f.s.pu.pos
  have rr := Int.le_of_lt r
  have j := f.j.lo; have u := f.j.hi
  have size := f.close xy
  have X := f.i.sum; have xl := f.i.lo
  by_cases low : mag q.delta ≤ 2*G*y
  · have h : 2*costH R y q ≤ 2*y*(G*G) := by rw [Int.mul_assoc]; have := f.ht low; omega
    have d : 2*mag q.delta ≤ 4*y*G := by rw [Int.mul_assoc,Int.mul_comm y G]; rw [Int.mul_assoc] at low; omega
    have m := Short.easy (two:=false) g z.2.2.1 j (by omega) X
    simp only [Short.smallCost,Bool.false_eq_true,if_false,Int.add_zero] at m
    exact f.ok f.pc h d m
  rw [Int.mul_assoc,Int.mul_comm G y] at low
  rw [Int.mul_comm G R] at size
  have d : 2*mag q.delta ≤ 6*R*G := by rw [Int.mul_assoc]; omega
  have m : 2*y ≤ 3*R := Int.le_of_mul_le_mul_right (by rw [Int.mul_assoc,Int.mul_assoc 3]; omega) g
  by_cases edge : x=R
  · by_cases pos : 0 ≤ a
    · rcases f.edge xy edge pos with h|h
      · have p := scaleSum rr h
        rw [Int.mul_right_comm 7] at p
        have mh := Short.hard (two:=false) g z.2.2.1 j m X
        simp only [Short.smallCost,Bool.false_eq_true,if_false,Int.add_zero] at mh
        exact f.ok p f.high d mh
      rw [Int.mul_comm G R] at h
      have k : 4*y ≤ 5*R := Int.le_of_mul_le_mul_right (by rw [Int.mul_assoc,Int.mul_assoc 5]; omega) g
      have d' : 2*mag q.delta ≤ 5*R*G := by rw [Int.mul_assoc]; omega
      exact f.ok f.pc f.high d' (boundary g z.2.2.1 j k (by omega))
    have a0 := scaleSum rr (show 2*mag a ≤ G by unfold mag; omega)
    rw [Int.mul_comm G R,Int.mul_assoc] at a0
    have tx := Int.mul_le_mul_of_nonneg_left (f.half xy).1 (Int.le_of_lt g)
    rw [Int.mul_comm G R] at tx
    have e := (f.half xy).2
    have de := f.delta
    rw [Int.mul_assoc 2 (mag a),Int.mul_assoc 2 G] at de
    have bd := f.joint
    have d' : 2*mag q.delta ≤ (3*R+y+9*G)*G := by
      have := Int.mul_pos g g
      simp only [Int.add_mul,Int.mul_assoc]; omega
    have k : 4*y ≤ 5*R := by
      have t := scaleSum (Int.le_of_lt g) z.2.2.1
      rw [Int.mul_assoc] at t
      apply Int.le_of_mul_le_mul_right _ g
      simp only [Int.add_mul,Int.mul_assoc] at d' ⊢
      omega
    have mt := Short.smallTail (two:=false) g z.2.2.1 j k X
    simp only [Short.smallCost,Bool.false_eq_true,if_false,Int.add_zero] at mt
    exact f.ok f.pc f.high d' mt
  have x2 := Int.le_of_dvd (show 0 < x-R by omega)
    (Int.dvd_sub f.i.gr (dc (by decide : (2:Int) ∣ 8) f.s.du))
  have := rng f.i.low
  exact f.ok f.pc f.high d (interior g r j m (by omega))

def BoundAll : Prop := ∀ (p k : Nat), 4 ≤ p →
  let N := radix p
  let R := N*N*radix k
  ∀ x a y b, R ≤ x → x < 2*R → R ≤ y → y < 2*R →
    valid N x a → valid N y b →
    let q := run N R x a y b
    N*N*errorNumerator R x a y b q < 9*(x+a)*(R*R)

theorem allInputs : BoundAll := by
  intro p k h
  have s := scales p k (by omega)
  have n : 16 ≤ radix p := radix_ge (k:=4) h
  dsimp only
  rw [Int.mul_assoc]
  intro x a y b l u l' u' vx vy
  have f := details s n (input s l u vx) (input s l' u' vy)
  have w := if h : x ≤ y then f.below h else f.above (by omega)
  unfold Short.Good at w
  simp only [Short.K,Bool.false_eq_true,if_false] at w
  have q := Int.mul_lt_mul_of_pos_right w (Int.mul_pos s.n.pos s.n.pos)
  generalize radix p * radix k = G at q ⊢
  generalize radix p = N at q ⊢
  let z := run N (N*G) x a y b
  let E := errorNumerator (N*G) x a y b z
  change 2*E*(N*N) < 2*9*(x+a)*(G*G)*(N*N) at q
  change N*N*E < 9*(x+a)*(N*G*(N*G))
  have a₁ : 2*E*(N*N)=2*(N*N*E) := by ac_rfl
  have a₂ : 2*9*(x+a)*(G*G)*(N*N)=2*(9*(x+a)*(N*G*(N*G))) := by ac_rfl
  rw [a₁,a₂] at q; omega
theorem upper : Bound := by
  intro p k h N R x a y b l u v w vx vy _ _ _
  exact allInputs p k h x a y b l u v w vx vy
#print axioms allInputs
#print axioms upper
end Division.Away
