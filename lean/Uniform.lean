import Signed
/-! A common statement for the three other rounding sequences. All
coordinates use the same units as Division.compute. -/
namespace Division
open Binary Units
structure Model where
  K : Int
  normalized : Int → Int → Int → Prop
  trace : Int → Int → Int → Int → Int → Int → Int → Trace

namespace Model
variable (m : Model)

def Fine (N S R x a y b : Int) : Prop :=
  let q := m.trace N S R x a y b
  N*mag y ≤ mag (x*S) ∧ (q.delta=0 ∨ N*mag y ≤ mag (q.delta*R))

def Err (N S R x a y b : Int) : Int :=
  let q := m.trace N S R x a y b
  N*N*mag ((q.z+q.w)*(y+b)-(x+a)*(S*R))

def Correct (N S R x a y b : Int) : Prop :=
  m.Err N S R x a y b < m.K*mag (x+a)*(S*R)

def Upper : Prop :=
  ∀ p : Nat, 4 ≤ p → let N := radix p
  ∀ x a y b : Int, x ≠ 0 → y ≠ 0 → m.normalized N x a → m.normalized N y b →
    (∃ S R, Pow S ∧ Pow R ∧ m.Fine N S R x a y b) ∧
    ∀ S R, Pow S → Pow R → m.Fine N S R x a y b → m.Correct N S R x a y b

def Sharp : Prop := m.Upper ∧
  ∀ A B : Int, 0 < A → 0 < B → A < m.K*B →
    ∃ P, ∀ p : Nat, P ≤ p → let N := radix p
      ∃ S R x a y b, Pow S ∧ Pow R ∧ x ≠ 0 ∧ y ≠ 0 ∧ m.normalized N x a ∧ m.normalized N y b ∧
        m.Fine N S R x a y b ∧ A*(mag (x+a)*(S*R)) < B*m.Err N S R x a y b

structure Laws : Prop where
  pos : 0 < m.K
  neg : ∀ {N x a}, Prec N → m.normalized N x a → m.normalized N (-x) (-a)
  mul : ∀ {N A x a}, Prec N → Pow A → m.normalized N x a → m.normalized N (A*x) (A*a)
  fx : ∀ {N S R x a y b}, Prec N → 0 < y →
    m.trace N S R (-x) (-a) y b = flipX (m.trace N S R x a y b)
  fy : ∀ {N S R x a y b}, Prec N → y ≠ 0 →
    m.trace N S R x a (-y) (-b) = flipY (m.trace N S R x a y b)
  lift : ∀ {N S R x a y b A B T V U}, Prec N → 0 < y → Pow B → Pow T → Pow V →
    A*U = B*T*S → U = V*R → m.Fine N S R x a y b →
    m.trace N U U (A*x) (A*a) (B*y) (B*b) = liftTrace B T V (m.trace N S R x a y b)
  reduced : ∀ (p k : Nat), 4 ≤ p → let N := radix p
    let R := N*N*radix k
    ∀ x a y b, R ≤ x → x < 2*R → R ≤ y → y < 2*R →
      m.normalized N x a → m.normalized N y b →
      N*N*errorNumerator R x a y b (m.trace N R R x a y b) < m.K*(x+a)*(R*R)

variable {m} {N S R x a y b A B T V U : Int}
theorem Laws.reduction (w : m.Laws) (p k : Nat) (hp : 4 ≤ p)
    (np : N = radix p) (up : U = N*N*radix k)
    (yp : 0 < y) (vx : m.normalized N x a) (vy : m.normalized N y b)
    (sp : Pow S) (rp : Pow R) (ap : Pow A) (bp : Pow B) (tp : Pow T) (vp : Pow V)
    (inScale : A*U = B*T*S) (outScale : U = V*R)
    (xl : U ≤ A*x) (xu : A*x < 2*U) (yl : U ≤ B*y) (yu : B*y < 2*U)
    (en : m.Fine N S R x a y b) : m.Correct N S R x a y b := by
  have n : Prec N := by rw [np]; exact (scales p 0 (by omega)).n
  have g := w.reduced p k hp
  dsimp only at g
  rw [← np,← up] at g
  have h := g _ _ _ _ xl xu yl yu (w.mul n ap vx) (w.mul n bp vy)
  rw [w.lift n yp bp tp vp inScale outScale en] at h
  let q := m.trace N S R x a y b
  have pos := ((bp.mul tp).mul vp).pos
  have num : (A*x+A*a)*(U*U) = B*T*V*((x+a)*(S*R)) := by
    rw [← Int.mul_add,← Int.mul_assoc,Int.mul_right_comm A,inScale,outScale]; ac_rfl
  have out : (T*V*q.z+T*V*q.w)*(B*y+B*b) = B*T*V*((q.z+q.w)*(y+b)) := by
    rw [← Int.mul_add,← Int.mul_add]; ac_rfl
  simp only [errorNumerator,liftTrace] at h
  rw [out,num,← Int.mul_sub,mag_left pos,Int.mul_left_comm (N*N),Int.mul_assoc m.K,
    num,Int.mul_left_comm m.K] at h
  unfold Correct Err
  dsimp only
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt pos)
  exact Int.lt_of_lt_of_le h (Int.mul_le_mul_of_nonneg_left
    (by
      rw [Int.mul_assoc m.K (mag (x+a))]
      exact Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_right (bounds _).2.2.1 (Int.le_of_lt (sp.mul rp).pos)) (Int.le_of_lt w.pos))
    (Int.le_of_lt pos))

theorem Laws.positive (w : m.Laws) {p : Nat} (hp : 4 ≤ p) (xp : 0 < x) (yp : 0 < y)
    (vx : m.normalized (radix p) x a) (vy : m.normalized (radix p) y b)
    (sp : Pow S) (rp : Pow R) (en : m.Fine (radix p) S R x a y b) :
    m.Correct (radix p) S R x a y b := by
  obtain ⟨X,px,hx,lx⟩ := binade xp
  obtain ⟨Y,py,hy,ly⟩ := binade yp
  let N := radix p
  let F := N*N*2
  have fp : Pow F := ((pow_radix p).mul (pow_radix p)).mul (pow_radix 1)
  let U := F*X*Y*S*R
  let A := F*Y*S*R
  let B := F*X*S*R
  let T := F*Y*Y*R
  let V := F*X*Y*S
  have ap : Pow A := ((fp.mul py).mul sp).mul rp
  have bp : Pow B := ((fp.mul px).mul sp).mul rp
  have tp : Pow T := ((fp.mul py).mul py).mul rp
  have vp : Pow V := ((fp.mul px).mul py).mul sp
  obtain ⟨l,eq⟩ := ((px.mul py).mul sp).mul rp
  have up : U = N*N*radix (l+1) := by
    have g : radix (l+1) = radix l*2 := by unfold radix; rw [Nat.pow_succ,Int.ofNat_mul]; rfl
    change X*Y*S*R = radix l at eq
    unfold U F; rw [g,← eq]; ac_rfl
  have ax : A*X = U := by unfold A U; ac_rfl
  have by' : B*Y = U := by unfold B U; ac_rfl
  apply w.reduction p (l+1) hp rfl up yp vx vy sp rp ap bp tp vp
  · unfold A B T U; ac_rfl
  · rfl
  · rw [← ax]; exact Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt ap.pos)
  · rw [← ax,Int.mul_left_comm]; exact Int.mul_lt_mul_of_pos_left lx ap.pos
  · rw [← by']; exact Int.mul_le_mul_of_nonneg_left hy (Int.le_of_lt bp.pos)
  · rw [← by',Int.mul_left_comm]; exact Int.mul_lt_mul_of_pos_left ly bp.pos
  · exact en

theorem Laws.divisor_pos (w : m.Laws) {p : Nat} (hp : 4 ≤ p) (xn : x ≠ 0) (yp : 0 < y)
    (vx : m.normalized (radix p) x a) (vy : m.normalized (radix p) y b)
    (sp : Pow S) (rp : Pow R) (en : m.Fine (radix p) S R x a y b) :
    m.Correct (radix p) S R x a y b := by
  have n := (scales p 0 (by omega)).n
  by_cases pos : 0 < x
  · exact w.positive hp pos yp vx vy sp rp en
  have f : m.Fine (radix p) S R (-x) (-a) y b := by
    simpa only [Fine,w.fx n yp,flipX,Int.neg_mul,mag_neg,Int.neg_eq_zero] using en
  have h := w.positive hp (by omega) yp (w.neg n vx) vy sp rp f
  simpa only [Correct,Err,w.fx n yp,flipX,neg_sum,Int.neg_mul,neg_diff,mag_neg] using h

theorem grids (m : Model) (N x a y b : Int) (xn : x ≠ 0) :
    ∃ S R, Pow S ∧ Pow R ∧ m.Fine N S R x a y b := by
  let K := (N*mag y).toNat
  have g : N*mag y ≤ radix K := by
    have := Nat.lt_two_pow_self (n:=K)
    unfold radix K at *; omega
  have f (t : Int) (tn : t ≠ 0) : N*mag y ≤ mag (t*radix K) := by
    have p := (pow_radix K).pos
    rw [magMul _ (Int.le_of_lt p)]
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ mag t by unfold mag; omega) (Int.le_of_lt p)
    omega
  refine ⟨_,_,pow_radix K,pow_radix K,f x xn,?_⟩
  exact Classical.or_iff_not_imp_left.mpr (f _)

theorem Laws.upper (w : m.Laws) : m.Upper := by
  intro p hp N x a y b xn yn vx vy
  refine ⟨grids m N x a y b xn,fun S R sp rp en => ?_⟩
  by_cases pos : 0 < y
  · exact w.divisor_pos hp xn pos vx vy sp rp en
  have n := (scales p 0 (by omega)).n
  have f : m.Fine (radix p) S R x a (-y) (-b) := by
    simpa only [Fine,w.fy n yn,flipY,mag_neg] using en
  have h := w.divisor_pos hp xn (by omega) vx (w.neg n vy) sp rp f
  simpa only [Correct,Err,w.fy n yn,flipY,neg_sum,Int.neg_mul,Int.mul_neg,Int.neg_neg] using h
#print axioms Laws.upper
end Model
end Division
