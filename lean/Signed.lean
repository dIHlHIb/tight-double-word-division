import Transform
import Both
namespace Division
open Binary
namespace Units
variable {N S R x a y b A B T U V : Int}

/-- The second correction can be compared before invoking the final division. -/
theorem delta_mul (n : Prec N) (yp : 0 < y)
    (bp : Pow B) (tp : Pow T) (inScale : A*U = B*T*S)
    (one : Bool) (fine : N*mag y ≤ mag (x*S)) :
    (run one N U (A*x) (A*a) (B*y) (B*b)).delta =
      B*T*(compute one N S R x a y b).delta := by
  have yy : ¬ y < 0 := by omega
  have xt (z : Int) : A*z*U = B*T*(z*S) := by
    rw [Int.mul_right_comm,inScale]; ac_rfl
  have scale (z q : Int) : B*z*(T*q) = B*T*(z*q) := by ac_rfl
  have first : divide N (B*T*(x*S)) (B*y) = T*divide N (x*S) y := by
    rw [Int.mul_assoc B T]
    rw [posmag (Int.le_of_lt yp)] at fine
    exact divide_mul n bp.pos tp yp (.inr fine)
  have sub (x y : Int) : B*T*x-B*T*y = B*T*(x-y) := (Int.mul_sub ..).symm
  have add (x y : Int) : B*T*x+B*T*y = B*T*(x+y) := (Int.mul_add ..).symm
  cases one <;> simp only [run,compute,signedDiv,yy,if_false,if_true,Bool.false_eq_true,
    xt,first,scale,round_mul n (bp.mul tp),sub,add,fast_mul n (bp.mul tp)]

theorem reduced (p k : Nat) (hp : 4 ≤ p) (hk : 1 ≤ k)
    (np : N = radix p) (up : U = N*N*radix k)
    (yp : 0 < y) (vx : valid N x a) (vy : valid N y b)
    (sp : Pow S) (rp : Pow R) (ap : Pow A) (bp : Pow B) (tp : Pow T) (vp : Pow V)
    (inScale : A*U = B*T*S) (outScale : U = V*R)
    (xl : U ≤ A*x) (xu : A*x < 2*U) (yl : U ≤ B*y) (yu : B*y < 2*U)
    (en : Enough N S R x a y b) : Correct N S R x a y b := by
  have n : Prec N := by rw [np]; exact (scales p 0 (by omega)).n
  have h := upperFine p k hp hk
  dsimp only at h
  rw [← np,← up] at h
  obtain ⟨_,eq,bd⟩ := h _ _ _ _ xl xu yl yu (valid_mul n ap vx) (valid_mul n bp vy)
  have delta := congrArg Trace.delta eq
  rw [delta_mul (R:=R) n yp bp tp inScale true en.1,
    delta_mul (R:=R) n yp bp tp inScale false en.1] at delta
  have de := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (bp.mul tp).pos) delta
  have trueFine : (compute true N S R x a y b).delta = 0 ∨
      N*mag y ≤ mag ((compute true N S R x a y b).delta*R) := by rw [de]; exact en.2
  have t := lift (a:=a) (b:=b) n yp bp tp vp inScale outScale true en.1 trueFine
  have f := lift (a:=a) (b:=b) n yp bp tp vp inScale outScale false en.1 en.2
  rw [t,f] at eq
  rw [f] at bd
  exact ⟨inject bp tp vp eq,transport (Int.le_of_lt (sp.mul rp).pos) bp tp vp inScale outScale _ bd⟩

theorem binade (xp : 0 < x) : ∃ X, Pow X ∧ X ≤ x ∧ x < 2*X := by
  let k := x.toNat.log2
  have a := Nat.log2_self_le (show x.toNat ≠ 0 by omega)
  have b := Nat.lt_log2_self (n:=x.toNat)
  rw [Nat.pow_succ] at b
  exact ⟨radix k,pow_radix k,by unfold radix k; omega,by unfold radix k; omega⟩

theorem positive {p : Nat} (hp : 4 ≤ p) (xp : 0 < x) (yp : 0 < y)
    (vx : valid (radix p) x a) (vy : valid (radix p) y b)
    (sp : Pow S) (rp : Pow R) (en : Enough (radix p) S R x a y b) :
    Correct (radix p) S R x a y b := by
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
  apply reduced p (l+1) hp (by omega) rfl up yp vx vy sp rp ap bp tp vp
  · unfold A B T U; ac_rfl
  · rfl
  · rw [← ax]; exact Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt ap.pos)
  · rw [← ax,Int.mul_left_comm]; exact Int.mul_lt_mul_of_pos_left lx ap.pos
  · rw [← by']; exact Int.mul_le_mul_of_nonneg_left hy (Int.le_of_lt bp.pos)
  · rw [← by',Int.mul_left_comm]; exact Int.mul_lt_mul_of_pos_left ly bp.pos
  · exact en

theorem divisor_pos {p : Nat} (hp : 4 ≤ p) (xn : x ≠ 0) (yp : 0 < y)
    (vx : valid (radix p) x a) (vy : valid (radix p) y b)
    (sp : Pow S) (rp : Pow R) (en : Enough (radix p) S R x a y b) :
    Correct (radix p) S R x a y b := by
  have n := (scales p 0 (by omega)).n
  by_cases pos : 0 < x
  · exact positive hp pos yp vx vy sp rp en
  exact change_x n yp en (positive hp (by omega) yp (valid_neg n vx) vy sp rp)

theorem exists_grid (N x a y b : Int) (xn : x ≠ 0) :
    ∃ S R, Pow S ∧ Pow R ∧ Enough N S R x a y b := by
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
end Units

theorem signedUpper : SignedUpper := by
  intro p hp N x a y b xn yn vx vy
  refine ⟨Units.exists_grid N x a y b xn,fun S R sp rp en => ?_⟩
  by_cases pos : 0 < y
  · exact Units.divisor_pos hp xn pos vx vy sp rp en
  have n := (scales p 0 (by omega)).n
  exact Units.change_y n yn en (Units.divisor_pos hp xn (by omega) vx (Units.valid_neg n vy) sp rp)

theorem main_result : SignedUpper ∧ FullLimit := ⟨signedUpper,fullLimit⟩

#print axioms signedUpper
#print axioms main_result
end Division
