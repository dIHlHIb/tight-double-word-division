import ShortSpec
namespace Division.Short
open Binary
set_option maxHeartbeats 650000
variable {N R x a y B t E V F L D U : Int} {two : Bool}

/-- A certificate for a short-product trace. F is the magnitude
of the negative low product in units of u², L is signed. -/
structure Data (two : Bool) (N R x a y B t E V F L D U : Int) : Prop where
  scale : R=N*N
  large : 256 ≤ N
  yx : y ≤ x
  xl : R+4*N ≤ x
  xu : x+4*N ≤ 2*R
  yl : R+4*N ≤ y
  yu : y+4*N ≤ 2*R
  tl : R+4*N ≤ t
  tu : t+4*N ≤ 2*R
  dx : 2*N ∣ x
  dy : 2*N ∣ y
  dt : 2*N ∣ t
  low : 0 < a ∧ a < N ∧ 0 < B ∧ B < N
  ec : 0 < E ∧ E < N ∧ y*t = x*R-E*R
  fc : 2*N+4 ≤ F ∧ 2*F ≤ 5*N ∧ 4 ∣ F
  product : if two then
      (N+2 ≤ V ∧ V+2 ≤ 2*N ∧ 2 ∣ V ∧ -R < B*t-V*R ∧ B*t-V*R < R ∧
        F+2 = E+V ∧ 8 ∣ F)
    else (0 < E*R+B*t-F*R ∧ E*R+B*t-F*R < 2*R)
  lc : L=2*N-F ∧ a-L < N
  dc : D=2*N+a-L-2 ∧ 8 ∣ D
  uc : 2*N+4 ≤ U ∧ U+4 ≤ 4*N ∧ 4 ∣ U ∧
    -(2*y) < D*R-U*y ∧ D*R-U*y < 2*y

theorem Data.trace (c : Data two N R x a y B t E V F L D U) (n : Prec N) (p : Pow N) :
    let q := run two N R x a y (-B)
    valid N x a ∧ valid N y (-B) ∧ N*y ≤ x*R ∧ N*y ≤ mag (q.delta*R) ∧
    q.z+q.w=(t+U)*R := by
  have hr := c.scale; have h := c.large
  have xl := c.xl; have xu := c.xu; have yl := c.yl; have yu := c.yu
  have tl := c.tl; have tu := c.tu
  obtain ⟨al,au,bl,bu⟩ := c.low
  have rp : 0 < R := by rw [hr]; exact Int.mul_pos n.pos n.pos
  have pr : Pow R := hr.symm ▸ p.mul p
  have yp : 0 < y := by omega
  have vx := validPair n p hr xl xu c.dx (by omega) au
  have vy := validPair (a:=-B) n p hr yl yu c.dy (by omega) (by omega)
  have nonnegR := Int.le_of_lt rp
  have nr := Int.mul_pos n.pos rp
  have rr := Int.mul_pos rp rp
  have size := Int.mul_le_mul_of_nonneg_right (show 256*N ≤ R by
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt n.pos); omega) nonnegR
  rw [Int.mul_assoc] at size
  have mult {v w : Int} (h : v ≤ w) := Int.mul_le_mul_of_nonneg_right h nonnegR
  have yx := mult c.yx
  have xx := mult xl; have xx' := mult xu
  have yy := mult yl; have yy' := mult yu
  have tt := mult tl; have tt' := mult tu
  simp only [Int.add_mul,Int.mul_assoc] at xx xx' yy yy' tt tt'
  have ny := Int.mul_le_mul_of_nonneg_left yl (Int.le_of_lt n.pos)
  have ny' := Int.mul_le_mul_of_nonneg_left yu (Int.le_of_lt n.pos)
  rw [Int.mul_add,Int.mul_left_comm N 4,←hr] at ny
  rw [Int.mul_add,Int.mul_left_comm N 4,Int.mul_left_comm N 2,←hr] at ny'
  obtain ⟨el,eu,ec⟩ := c.ec
  have el' := Int.mul_pos el rp
  have eu' := Int.mul_lt_mul_of_pos_right eu rp
  have rt : divide N (x*R) y=t := by
    apply divNear n yp p.twice c.dt
    · rw [Int.mul_left_comm N 2,←hr,Int.mul_assoc,Int.mul_comm R y]; omega
    · rw [Int.mul_left_comm N 2,←hr,Int.mul_assoc,Int.mul_comm R y]; omega
    · rw [Int.mul_assoc,Int.mul_comm t y]; omega
    · rw [Int.mul_assoc,Int.mul_comm t y]; omega
  have pk := p.mul pr
  have kr : N*(N*R)=R*R := by rw [←Int.mul_assoc,←hr]
  have gr {u : Int} (d : 2*N ∣ u) : 2*(N*R) ∣ u*R := by rw [←Int.mul_assoc]; exact factor d
  have rc : rn N (y*t)=x*R :=
    bin n pk.twice (scale_mul 2 kr) (by omega) (by omega) (gr c.dx) (.inl (by omega))
  obtain ⟨fl,fu,fd⟩ := c.fc
  have fl' := mult fl
  have fu' := mult fu
  rw [Int.add_mul,Int.mul_assoc] at fl'
  rw [Int.mul_assoc,Int.mul_assoc] at fu'
  have fd' : 4*R ∣ F*R := factor fd
  have rf : combine two N (y*t-x*R) (-B*t) = -(F*R) := by
    have prod := c.product
    unfold combine
    rw [show y*t-x*R = -(E*R) by omega,Int.neg_mul]
    split at prod
    · rename_i yes
      rw [if_pos yes,rn_neg n]
      obtain ⟨vl,vu,vd,v₁,v₂,fv,fd8⟩ := prod
      have vg := mult vl
      have vh := mult vu
      rw [Int.add_mul] at vg
      rw [Int.add_mul,Int.mul_assoc] at vh
      have rv : rn N (B*t) = V*R :=
        bin n pr.twice (scale_mul 2 (show N*R=N*R by rfl))
          (by omega) (by omega) (factor vd) (.inl (by omega))
      rw [rv,show -(E*R)+ -(V*R) = -((E+V)*R) by rw [Int.add_mul]; omega,rn_neg n,← fv,Int.add_mul]
      exact congrArg Neg.neg (bin n (p4 pr) (scale_mul 4 (show N*R=N*R by rfl))
        (by omega) (by omega) fd' (.inr ⟨by omega,by omega,by rw [show 2*(4*R)=8*R by omega]; exact factor fd8⟩))
    · rename_i no
      rw [if_neg no,show -(E*R)+ -(B*t) = -(E*R+B*t) by omega,rn_neg n]
      exact congrArg Neg.neg (bin n (p4 pr) (scale_mul 4 (show N*R=N*R by rfl))
        (by omega) (by omega) fd' (.inl (by omega)))
  obtain ⟨lc,la⟩ := c.lc
  have lr : L*R=2*(N*R)-F*R := by rw [lc,Int.sub_mul,Int.mul_assoc]
  have lw : Word N (L*R) := ⟨_,pr,times ..,by unfold mag; omega⟩
  have rh : rn N (x*R + -(F*R))=x*R-2*(N*R) :=
    bin n pk.twice (scale_mul 2 kr) (by omega) (by omega)
      (Int.dvd_sub (gr c.dx) (Int.dvd_refl _)) (.inl (by omega))
  have pw : Word N (2*(N*R)) :=
    ⟨_,pr.twice,by rw [Int.mul_left_comm 2 N]; exact times ..,
      by rw [Int.mul_left_comm N 2]; unfold mag; omega⟩
  have hl : fast N (x*R) (-(F*R))=(x*R-2*(N*R),L*R) := by
    unfold fast; dsimp only
    rw [rh,show x*R-2*(N*R)-x*R= -(2*(N*R)) by omega,pw.neg.fix n,
        show -(F*R) - -(2*(N*R))=L*R by omega,lw.fix n]
  have rpi : rn N (x*R-(x*R-2*(N*R)))=2*(N*R) := by
    rw [show x*R-(x*R-2*(N*R))=2*(N*R) by omega,pw.fix n]
  have rd : rn N (a*R-L*R)=a*R-L*R := by
    have ua := Int.mul_lt_mul_of_pos_right la rp
    rw [Int.sub_mul] at ua
    have := Int.mul_pos al rp
    exact Word.fix ⟨_,pr,Int.dvd_sub (times ..) (times ..),by unfold mag; omega⟩ n
  obtain ⟨dc',dd⟩ := c.dc
  have dr : D*R=2*(N*R)+a*R-L*R-2*R := by
    rw [dc',Int.sub_mul,Int.sub_mul,Int.add_mul,Int.mul_assoc]
  have rd' : rn N (2*(N*R)+(a*R-L*R))=D*R := by
    have ua := Int.mul_lt_mul_of_pos_right la rp
    rw [Int.sub_mul] at ua
    have := Int.mul_pos al rp
    exact bin n (p4 pr) (scale_mul 4 (show N*R=N*R by rfl))
      (by omega) (by omega) (Binary.dc (by decide : (4:Int) ∣ 8) (factor dd))
      (.inr ⟨by omega,by omega,by rw [show 2*(4*R)=8*R by omega]; exact factor dd⟩)
  obtain ⟨ul,uu,ud,ul',uu'⟩ := c.uc
  have gl := Int.mul_le_mul_of_nonneg_right ul (Int.le_of_lt yp)
  have gu := Int.mul_le_mul_of_nonneg_right uu (Int.le_of_lt yp)
  rw [Int.add_mul,Int.mul_assoc] at gl gu
  have dg : 4*R ∣ U*R := factor ud
  have rg : divide N (D*R*R) y=U*R := by
    apply divNear n yp (p4 pr) dg
    · have f := mult (show 2*(N*y) ≤ D*R by omega)
      rw [Int.mul_assoc] at f
      rw [Int.mul_right_comm N,Int.mul_left_comm]; omega
    · have f := Int.mul_lt_mul_of_pos_right (show D*R < 4*(N*y) by omega) rp
      rw [Int.mul_assoc 4] at f
      rw [Int.mul_right_comm N,Int.mul_left_comm]; omega
    · have f := Int.mul_lt_mul_of_pos_right ul' rp
      rw [Int.neg_mul,Int.mul_assoc 2,Int.sub_mul] at f
      rw [Int.mul_right_comm U,Int.mul_right_comm 4,Int.mul_assoc 4]; omega
    · have f := Int.mul_lt_mul_of_pos_right uu' rp
      rw [Int.sub_mul,Int.mul_assoc 2] at f
      rw [Int.mul_right_comm U,Int.mul_right_comm 4,Int.mul_assoc 4]; omega
  have out : (fast N (t*R) (U*R)).1 + (fast N (t*R) (U*R)).2=(t+U)*R := by
    have l := mult ul; have u := mult uu
    rw [Int.add_mul,Int.mul_assoc] at l u
    rw [Int.add_mul]
    exact fast_sum n ⟨_,pk.twice,gr c.dt,by rw [scale_mul 2 kr]; unfold mag; omega⟩
      ⟨_,p4 pr,dg,by rw [Int.mul_left_comm N 4]; unfold mag; omega⟩ (by unfold mag; omega)
  have fine : N*y ≤ mag (D*R*R) := by
    have f := Int.mul_le_mul_of_nonneg_left (show 1 ≤ R by omega) (show 0 ≤ D*R by omega)
    rw [Int.mul_one] at f
    unfold mag; omega
  refine ⟨vx,vy,by omega,?_,?_⟩ <;>
    simp only [run,rt,rc,rf,hl,rpi,rd,rd',rg] <;> assumption

#print axioms Data.trace
end Division.Short
