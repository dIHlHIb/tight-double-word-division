import ShortMargins
namespace Division.Short
open Binary
set_option maxHeartbeats 850000
variable {N T G R O x a y b : Int} {two : Bool} {q : Trace}

theorem Details.above (f : Details N T G R O x a y b two q) (xy : y < x) :
    Good two G R x a y b q := by
  have z := f.s.large f.n
  have g := f.s.pg.pos; have r := f.s.pu.pos
  have gr := Int.le_of_lt g; have rr := Int.le_of_lt r
  have j := f.j.lo
  have i := rng f.i.low
  have gap := Int.le_of_dvd (show 0 < x-y by omega) (Int.dvd_sub f.i.gr f.j.gr)
  have h : 2*costH R y q ≤ 4*y*(G*G) := by
    have := f.hc; rw [Int.mul_assoc] at this; rw [Int.mul_assoc]; omega
  by_cases unit : y=R
  · have u := f.exactC unit
    have m := scaleSum rr u.2
    rw [Int.mul_right_comm 4] at m
    have p : 2*total R a y b q*R ≤ 8*R*(G*G) := by
      rw [Int.mul_assoc 2,Int.mul_assoc 8]; rw [Int.mul_assoc 4] at m; omega
    have d : 2*mag q.delta ≤ 6*R*G := by rw [Int.mul_assoc,Int.mul_comm R G]; omega
    exact f.ok p h d (by rw [unit]; exact unitSide g r (by omega))
  have y2 := Int.le_of_dvd (show 0 < y-R by omega)
    (Int.dvd_sub f.j.gr (dc (by decide : (2:Int) ∣ 8) f.s.du))
  have x4 : R+4*G ≤ x := by omega
  have a0 : x-G ≤ x+a := by omega
  by_cases big : 3*R ≤ 2*x
  · have p := charge (G:=G) (a:=a) (y:=y) (b:=b) (q:=q) rr two (10*R+2*smallCost two R) 10 2
      (by have := f.rough; omega) rfl
    have d : 2*mag q.delta ≤ 8*R*G := by rw [Int.mul_assoc,Int.mul_comm R G]; have := f.size; omega
    exact f.ok p h d (upperSide g z.2.2.1 j xy a0 x4 (.inr ⟨big,by omega⟩) (by omega))
  have sm := f.small x4 (by omega)
  have tx := Int.mul_le_mul_of_nonneg_left f.tx gr
  have e := f.tr.error
  have de := f.delta
  rw [Int.mul_comm G x] at tx
  have bd : total R a y b q ≤ 6*(G*G) := by
    have ff := f.rough; have := Int.mul_pos g g
    unfold smallCost at ff; split at ff <;> omega
  by_cases l : G ≤ 2*mag a
  · have p := charge (G:=G) (a:=a) (y:=y) (b:=b) (q:=q) rr two (8*R+2*smallCost two R) 8 2
      (by have := sm.1 l; omega) rfl
    have al := scaleSum rr f.i.low
    rw [Int.mul_comm G R] at al
    have d : 2*mag q.delta ≤ (2*y+2*x+2*R+12*G)*G := by
      simp only [Int.add_mul,Int.mul_assoc] at de ⊢
      omega
    exact f.ok p h d (upperSide g z.2.2.1 j xy a0 x4 (.inl (by omega)) (by omega))
  have p := charge (G:=G) (a:=a) (y:=y) (b:=b) (q:=q) rr two (9*R+2*smallCost two R) 9 2
    (sm.2 (by omega)) rfl
  have al := scaleSum rr (show 2*mag a ≤ G by omega)
  rw [Int.mul_comm G R,Int.mul_assoc] at al
  have d : 2*mag q.delta ≤ (2*y+2*x+R+12*G)*G := by
    simp only [Int.add_mul,Int.mul_assoc] at de ⊢
    omega
  exact f.ok p h d (upperSide g z.2.2.1 j xy a0 x4 (.inl (by omega)) (by omega))

theorem Details.below (f : Details N T G R O x a y b two q) (xy : x ≤ y) :
    Good two G R x a y b q := by
  have z := f.s.large f.n
  have g := f.s.pg.pos; have r := f.s.pu.pos
  have rr := Int.le_of_lt r
  have j := f.j.lo; have u := f.j.hi
  obtain ⟨size,tot,paired⟩ := f.close xy
  have p := charge (G:=G) (a:=a) (y:=y) (b:=b) (q:=q) rr two (8*R+smallCost two R) 8 1
    (by rw [Int.one_mul]; exact tot) (by rw [Int.one_mul])
  by_cases low : mag q.delta ≤ 2*G*y
  · have h : 2*costH R y q ≤ 2*y*(G*G) := by rw [Int.mul_assoc]; have := f.ht low; omega
    have d : 2*mag q.delta ≤ 4*y*G := by rw [Int.mul_assoc,Int.mul_comm y G]; rw [Int.mul_assoc] at low; omega
    exact f.ok p h d (easy g z.2.2.1 j (by omega) f.i.sum)
  have h : 2*costH R y q ≤ 4*y*(G*G) := by
    have := f.hc; rw [Int.mul_assoc] at this; rw [Int.mul_assoc]; omega
  rw [Int.mul_assoc,Int.mul_comm G y] at low
  rw [Int.mul_comm G R] at size
  by_cases l : G ≤ 2*mag a
  · have p' := charge (G:=G) (a:=a) (y:=y) (b:=b) (q:=q) rr two (7*R+smallCost two R) 7 1
      (by rw [Int.one_mul]; exact paired l) (by rw [Int.one_mul])
    have d : 2*mag q.delta ≤ 6*R*G := by rw [Int.mul_assoc]; omega
    have m : 2*y ≤ 3*R := Int.le_of_mul_le_mul_right (by rw [Int.mul_assoc,Int.mul_assoc 3]; omega) g
    exact f.ok p' h d (hard g z.2.2.1 j m f.i.sum)
  have a0 := scaleSum rr (show 2*mag a ≤ G by omega)
  rw [Int.mul_comm G R,Int.mul_assoc] at a0
  have tx := Int.mul_le_mul_of_nonneg_left (f.half xy).1 (Int.le_of_lt g)
  rw [Int.mul_comm G R] at tx
  have e := (f.half xy).2
  have de := f.delta
  rw [Int.mul_assoc 2 (mag a),Int.mul_assoc 2 G] at de
  have bd : 2*total R a y b q ≤ 9*(G*G) := by
    have := Int.mul_pos g g
    unfold smallCost at tot; split at tot <;> omega
  have d : 2*mag q.delta ≤ (3*R+y+9*G)*G := by
    simp only [Int.add_mul,Int.mul_assoc]; omega
  have m : 4*y ≤ 5*R := by
    have t := scaleSum (Int.le_of_lt g) z.2.2.1
    rw [Int.mul_assoc] at t
    apply Int.le_of_mul_le_mul_right _ g
    simp only [Int.add_mul,Int.mul_assoc] at d ⊢
    omega
  exact f.ok p h d (smallTail g z.2.2.1 j m f.i.sum)

def BoundAll : Prop := ∀ (two : Bool) (p k : Nat), 4 ≤ p →
  let N := radix p
  let R := N*N*radix k
  ∀ x a y b, R ≤ x → x < 2*R → R ≤ y → y < 2*R →
    valid N x a → valid N y b →
    let q := run two N R x a y b
    N*N*errorNumerator R x a y b q < K two*(x+a)*(R*R)

theorem allInputs : BoundAll := by
  intro two p k h
  have s := scales p k (by omega)
  have n : 16 ≤ radix p := radix_ge (k:=4) h
  dsimp only
  rw [Int.mul_assoc]
  intro x a y b l u l' u' vx vy
  have f := details two s n (input s l u vx) (input s l' u' vy)
  have w := if h : x ≤ y then f.below h else f.above (by omega)
  unfold Good at w
  have q := Int.mul_lt_mul_of_pos_right w (Int.mul_pos s.n.pos s.n.pos)
  generalize radix p * radix k = G at q ⊢
  generalize radix p = N at q ⊢
  let z := run two N (N*G) x a y b
  let E := errorNumerator (N*G) x a y b z
  change 2*E*(N*N) < 2*K two*(x+a)*(G*G)*(N*N) at q
  change N*N*E < K two*(x+a)*(N*G*(N*G))
  have a₁ : 2*E*(N*N)=2*(N*N*E) := by ac_rfl
  have a₂ : 2*K two*(x+a)*(G*G)*(N*N)=2*(K two*(x+a)*(N*G*(N*G))) := by ac_rfl
  rw [a₁,a₂] at q; omega
theorem upper : Bound := by
  intro two p k h N R x a y b l u v w vx vy _ _ _
  exact allInputs two p k h x a y b l u v w vx vy
#print axioms allInputs
#print axioms upper
end Division.Short
