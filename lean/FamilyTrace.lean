import Trial
namespace Division
open Binary
set_option maxHeartbeats 650000
set_option linter.unusedVariables false
variable {N R x a y B t E V F L D U : Int}

/-- The low divisor is -B. E, V, F are positive magnitudes in units of u².
D and U are the two rounded corrections in the same units. -/
structure Cells (N R x a y B t E V F L D U : Int) : Prop where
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
  vc : N+2 ≤ 2*V ∧ V < N ∧ -R < 2*(B*t-V*R) ∧ 2*(B*t-V*R) < R
  fc : F=E+V-1 ∧ N < F ∧ F < 2*N ∧ 4 ∣ F
  lc : L=2*N-F ∧ L < a
  dc : D=2*N+a-L-2 ∧ 8 ∣ D
  uc : 2*N+4 ≤ U ∧ U+4 ≤ 4*N ∧ 4 ∣ U ∧
    -(2*y) < D*R-U*y ∧ D*R-U*y < 2*y

theorem divNear {X Y Z d : Int} (n : Prec N) (hy : 0 < Y) (p : Pow d)
    (dz : d ∣ Z) (lo : N*d*Y ≤ 2*X) (hi : X < N*d*Y)
    (l : -(d*Y) < 2*(X-Z*Y)) (u : 2*(X-Z*Y) < d*Y) :
    divide N X Y = Z := by
  have k := (divide_cell (x:=X) n hy).2.2.2
  rw [Int.mul_right_comm N d Y] at lo hi
  have p' := Int.mul_pos n.pos hy
  have pp := Int.mul_pos p' p.pos
  rw [gapDiv p' p (by unfold mag; omega : N*Y*d ≤ 2*mag X)
    (by unfold mag; omega)] at k
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hy)
  exact k.unique (Int.mul_pos p.pos hy) ⟨factor dz,.inl (by unfold mag; omega)⟩

private theorem validPair (n : Prec N) (p : Pow N) (hr : R=N*N)
    (lo : R+4*N ≤ x) (hi : x+4*N ≤ 2*R) (dx : 2*N ∣ x)
    (l : -N < a) (u : a < N) : valid N x a := by
  have z := n.pos
  have r := Int.mul_pos z z
  exact ⟨⟨_,p.twice,dx,by rw [scale_mul 2 hr.symm]; unfold mag; omega⟩,
    ⟨_,Pow.one,Int.one_dvd _,by rw [Int.mul_one]; unfold mag; omega⟩,
    bin n p.twice (scale_mul 2 hr.symm) (by omega) (by omega) dx (.inl (by omega))⟩

theorem Cells.trace (c : Cells N R x a y B t E V F L D U) (n : Prec N) (p : Pow N) :
    let q := run false N R x a y (-B)
    valid N x a ∧ valid N y (-B) ∧ Fine N R x a y (-B) ∧
    run true N R x a y (-B) = q ∧ q.t=t ∧ q.delta=D*R ∧ q.g=U*R ∧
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
  obtain ⟨vl,vu,v₁,v₂⟩ := c.vc
  have vg := mult vl
  rw [Int.add_mul,Int.mul_assoc] at vg
  have vh := Int.mul_lt_mul_of_pos_right vu rp
  have vh2 := mult (show V+1 ≤ N by omega)
  rw [Int.add_mul,Int.one_mul] at vh2
  have rv : rn N (-B*t) = -(V*R) := by
    rw [Int.neg_mul,rn_neg n]
    exact congrArg Neg.neg (bin n pr rfl (by omega) (by omega) (times ..) (.inl (by omega)))
  have rs : rn N (x*R + -(V*R)) = x*R :=
    bin n pk.twice (scale_mul 2 kr) (by omega) (by omega) (gr c.dx) (.inl (by omega))
  have sf : fast N (x*R) (-(V*R)) = (x*R,-(V*R)) := by
    have ww := rounded n (-B*t); rw [rv] at ww
    unfold fast; dsimp only
    rw [rs,Int.sub_self,rn_zero n,Int.sub_zero,ww.fix n]
  obtain ⟨fc,fl,fu,fd⟩ := c.fc
  have fl' := Int.mul_lt_mul_of_pos_right fl rp
  have fu' := Int.mul_lt_mul_of_pos_right fu rp
  rw [Int.mul_assoc] at fu'
  have fe := Int.mul_le_mul_of_nonneg_right (show F+1 ≤ 2*N-1 by obtain ⟨m,hm⟩ := fd; omega) nonnegR
  rw [Int.add_mul,Int.one_mul,Int.sub_mul,Int.mul_assoc,Int.one_mul] at fe
  have fd' : 4*R ∣ F*R := factor fd
  have fm : F*R=E*R+V*R-R := by rw [fc,Int.sub_mul,Int.add_mul,Int.one_mul]
  have rf : rn N (-(V*R)+(y*t-x*R)) = -(F*R) := by
    rw [show -(V*R)+(y*t-x*R) = -(E*R+V*R) by omega,rn_neg n]
    exact congrArg Neg.neg (bin n pr.twice (scale_mul 2 (show N*R=N*R by rfl))
      (by omega) (by omega) (Binary.dc (by decide : (2:Int) ∣ 4) fd')
      (.inr ⟨by omega,by omega,by rw [show 2*(2*R)=4*R by omega]; exact fd'⟩))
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
    have := Int.mul_lt_mul_of_pos_right la rp
    have := Int.mul_lt_mul_of_pos_right au rp
    exact Word.fix ⟨_,pr,Int.dvd_sub (times ..) (times ..),by unfold mag; omega⟩ n
  obtain ⟨dc',dd⟩ := c.dc
  have dr : D*R=2*(N*R)+a*R-L*R-2*R := by
    rw [dc',Int.sub_mul,Int.sub_mul,Int.add_mul,Int.mul_assoc]
  have rd' : rn N (2*(N*R)+(a*R-L*R))=D*R := by
    have := Int.mul_lt_mul_of_pos_right la rp
    have := Int.mul_lt_mul_of_pos_right au rp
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
  have qeq : (run false N R x a y (-B)).pi = x*R-(run false N R x a y (-B)).h := by
    simp only [run,rt,rc,rv,sf,rf,hl,rpi]; omega
  refine ⟨vx,vy,⟨by omega,Or.inr ?_⟩,same n qeq,?_⟩ <;>
    simp only [run,rt,rc,rv,sf,rf,hl,rpi,Bool.false_eq_true,if_false,rd,rd',rg,
      out,true_and] <;> assumption
#print axioms Cells.trace
end Division
