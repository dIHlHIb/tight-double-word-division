import Away
namespace Division.Away
open Binary
set_option maxHeartbeats 1000000
variable {N R x A y B t E V L H D : Int}

structure Data (N R x A y B t E V L H D : Int) : Prop where
  scale : R=N*N
  large : 256 ≤ N
  yx : y ≤ x
  xl : R+8*N ≤ x
  xu : x+8*N ≤ 2*R
  yl : R+4*N ≤ y
  yu : y+4*N ≤ 2*R
  tl : R+8*N ≤ t
  tu : t+4*N ≤ 2*R
  dx : 2*N ∣ x
  dy : 2*N ∣ y
  dt : 2*N ∣ t
  low : 0 < A ∧ A < N ∧ 0 < B ∧ B < N
  ec : 0 < E ∧ E < N ∧ y*t = x*R+E*R
  vc : N+2 ≤ V ∧ V+2 ≤ 2*N ∧ 2 ∣ V ∧ -R < B*t-V*R ∧ B*t-V*R < R
  lc : L = V-2*N+E ∧ 0 < L ∧ L < N
  hc : H = A+L+1 ∧ N+2 ≤ H ∧ H < 2*N ∧ 2 ∣ H
  dc : D = 2*N+H+2 ∧ 4 ∣ D ∧ -(2*y) < D*R-3*N*y ∧ D*R-3*N*y < 2*y

theorem normalized (n : Prec N) (p : Pow N) (hr : R=N*N)
    (lo : R+4*N ≤ x) (hi : x+4*N ≤ 2*R) (dx : 2*N ∣ x)
    (l : -N < A) (u : A < N) : valid N x A := by
  have z := n.pos
  have r := Int.mul_pos z z
  refine ⟨⟨_,p.twice,dx,by rw [scale_mul 2 hr.symm]; unfold mag; omega⟩,
    ⟨_,Pow.one,Int.one_dvd _,by rw [Int.mul_one]; unfold mag; omega⟩,?_⟩
  exact bin n p.twice (scale_mul 2 hr.symm) (by unfold mag; omega) (by unfold mag; omega) dx (by omega)

theorem Data.trace (c : Data N R x A y B t E V L H D) (n : Prec N) (p : Pow N) :
    let q := run N R x (-A) y B
    valid N x (-A) ∧ valid N y B ∧ N*y ≤ x*R ∧ N*y ≤ mag (q.delta*R) ∧
    q.z+q.w=(t-3*N)*R := by
  have hr := c.scale; have h := c.large
  have xl := c.xl; have xu := c.xu; have yl := c.yl; have yu := c.yu
  have tl := c.tl; have tu := c.tu
  obtain ⟨al,au,bl,bu⟩ := c.low
  have rp : 0 < R := by rw [hr]; exact Int.mul_pos n.pos n.pos
  have pr : Pow R := hr.symm ▸ p.mul p
  have yp : 0 < y := by omega
  have vx := normalized (A:=-A) n p hr (by omega) (by omega) c.dx (by omega) (by omega)
  have vy := normalized (A:=B) n p hr yl yu c.dy (by omega) (by omega)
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
  have rt : div N (x*R) y=t := by
    apply quotient n yp p.twice c.dt
    · rw [Int.mul_left_comm N 2,←hr,Int.mul_assoc,Int.mul_comm R y]; unfold mag; omega
    · rw [Int.mul_left_comm N 2,←hr,Int.mul_assoc,Int.mul_comm R y]; unfold mag; omega
    · rw [Int.mul_assoc,Int.mul_comm t y]; omega
  have pk := p.mul pr
  have kr : N*(N*R)=R*R := by rw [←Int.mul_assoc,←hr]
  have gr {u : Int} (d : 2*N ∣ u) : 2*(N*R) ∣ u*R := by rw [←Int.mul_assoc]; exact factor d
  have rc : near N (y*t)=x*R :=
    bin n pk.twice (scale_mul 2 kr) (by unfold mag; omega) (by unfold mag; omega) (gr c.dx) (by omega)
  obtain ⟨vl,vu,vd,v₁,v₂⟩ := c.vc
  have vg := mult vl
  have vh := mult vu
  rw [Int.add_mul] at vg
  rw [Int.add_mul,Int.mul_assoc] at vh
  have rv : near N (B*t) = V*R :=
    bin n pr.twice (scale_mul 2 (show N*R=N*R by rfl))
      (by unfold mag; omega) (by unfold mag; omega) (factor vd) (by omega)
  have rs : near N (x*R+V*R) = x*R+2*(N*R) :=
    bin n pk.twice (scale_mul 2 kr) (by unfold mag; omega) (by unfold mag; omega)
      (Int.dvd_add (gr c.dx) (Int.dvd_refl _)) (by omega)
  have pw : Word N (2*(N*R)) :=
    ⟨_,pr.twice,by rw [Int.mul_left_comm 2 N]; exact times ..,
      by rw [Int.mul_left_comm N 2]; unfold mag; omega⟩
  have ww : Word N (V*R-2*(N*R)) :=
    ⟨_,pr,Int.dvd_sub (times ..) (Int.dvd_trans (times ..) (times ..)),by unfold mag; omega⟩
  have sf : pair N (x*R) (V*R) = (x*R+2*(N*R),V*R-2*(N*R)) := by
    unfold pair; dsimp only
    rw [rs,show x*R+2*(N*R)-x*R=2*(N*R) by omega,fix n pw,fix n ww]
  obtain ⟨lc,lp,lu⟩ := c.lc
  have lr : L*R = V*R-2*(N*R)+E*R := by rw [lc,Int.add_mul,Int.sub_mul,Int.mul_assoc]
  have lo := Int.mul_pos lp rp; have hi := Int.mul_lt_mul_of_pos_right lu rp
  have lw : Word N (L*R) := ⟨_,pr,times ..,by unfold mag; omega⟩
  have rf : near N (V*R-2*(N*R)+(y*t-x*R)) = L*R := by
    rw [show V*R-2*(N*R)+(y*t-x*R) = L*R by omega,fix n lw]
  have rh : near N (x*R+2*(N*R)+L*R)=x*R+2*(N*R) :=
    bin n pk.twice (scale_mul 2 kr) (by unfold mag; omega) (by unfold mag; omega)
      (Int.dvd_add (gr c.dx) (Int.dvd_refl _)) (by omega)
  have zero : near N 0 = 0 := fix n (Word.zero n)
  have hl : pair N (x*R+2*(N*R)) (L*R) = (x*R+2*(N*R),L*R) := by
    simp only [pair,rh,Int.sub_self,zero,Int.sub_zero,fix n lw]
  have rpi : near N (x*R-(x*R+2*(N*R)))= -(2*(N*R)) := by
    rw [show x*R-(x*R+2*(N*R))= -(2*(N*R)) by omega,fix n pw.neg]
  obtain ⟨he,hlo,hhi,hd⟩ := c.hc
  have he' : H*R=A*R+L*R+R := by rw [he,Int.add_mul,Int.add_mul,Int.one_mul]
  have hu := Int.mul_lt_mul_of_pos_right hhi rp
  have hg := mult hlo
  rw [Int.mul_assoc] at hu
  rw [Int.add_mul] at hg
  have rd : near N (-A*R-L*R) = -(H*R) := by
    rw [Int.neg_mul]
    exact tie n pr.twice (scale_mul 2 (show N*R=N*R by rfl))
      (by unfold mag; omega) (by unfold mag; omega) (Int.dvd_neg.mpr (factor hd)) (.inl (by omega))
  obtain ⟨de,dd,dl,du⟩ := c.dc
  have dr : D*R=2*(N*R)+H*R+2*R := by rw [de,Int.add_mul,Int.add_mul,Int.mul_assoc]
  have rd' : near N (-(2*(N*R))+ -(H*R))= -(D*R) :=
    tie n (p4 pr) (scale_mul 4 (show N*R=N*R by rfl))
      (by unfold mag; omega) (by unfold mag; omega) (Int.dvd_neg.mpr (factor dd)) (.inl (by omega))
  have y3 := Int.mul_le_mul_of_nonneg_right (show 2 ≤ N by omega) (Int.le_of_lt yp)
  have grid : 4*R ∣ -(3*(N*R)) := by
    have dn : 4 ∣ N := (pow_radix 2).dvd p (by change 4 ≤ N; omega)
    exact Int.dvd_neg.mpr (Int.dvd_trans (factor dn) (times ..))
  have small : 2*(N*y) ≤ D*R ∧ D*R < 4*(N*y) := by rw [Int.mul_assoc] at dl du; omega
  have pos : 0 < D*R*R := Int.mul_pos (by have := Int.mul_pos n.pos yp; omega) rp
  have rg : div N (-(D*R)*R) y= -(3*(N*R)) := by
    apply quotient n yp (p4 pr) grid
    · have g := mult small.1
      rw [Int.mul_assoc] at g
      rw [Int.mul_right_comm N,Int.mul_left_comm,Int.neg_mul]; unfold mag; omega
    · have g := Int.mul_lt_mul_of_pos_right small.2 rp
      rw [Int.mul_assoc 4] at g
      rw [Int.mul_right_comm N,Int.mul_left_comm,Int.neg_mul]; unfold mag; omega
    · have f := Int.mul_lt_mul_of_pos_right dl rp
      have g := Int.mul_lt_mul_of_pos_right du rp
      rw [Int.neg_mul,Int.mul_assoc 2,Int.sub_mul,Int.mul_assoc 3,Int.mul_assoc 3] at f
      rw [Int.sub_mul,Int.mul_assoc 2,Int.mul_assoc 3,Int.mul_assoc 3] at g
      rw [Int.neg_mul,Int.neg_mul,Int.mul_assoc 3,Int.mul_right_comm N R y,Int.mul_right_comm 4,Int.mul_assoc 4]
      omega
  have out : (pair N (t*R) (-(3*(N*R)))).1 + (pair N (t*R) (-(3*(N*R)))).2=(t-3*N)*R := by
    have last : near N (t*R+ -(3*(N*R))) = t*R-2*(N*R) :=
      tie n pk.twice (scale_mul 2 kr) (by unfold mag; omega) (by unfold mag; omega)
        (Int.dvd_sub (gr c.dt) (Int.dvd_refl _)) (.inr (by omega))
    have one : Word N (N*R) := ⟨_,pr,times ..,by unfold mag; omega⟩
    unfold pair; dsimp only
    rw [last,show t*R-2*(N*R)-t*R = -(2*(N*R)) by omega,fix n pw.neg,
      show -(3*(N*R))- -(2*(N*R)) = -(N*R) by omega,fix n one.neg,Int.sub_mul,Int.mul_assoc 3]
    omega
  have fine : N*y ≤ mag (-(D*R)*R) := by
    have g := Int.mul_le_mul_of_nonneg_left (show 1 ≤ R by omega) (show 0 ≤ D*R by omega)
    rw [Int.mul_one] at g
    rw [Int.neg_mul]; unfold mag; omega
  refine ⟨vx,vy,by omega,?_,?_⟩ <;>
    simp only [run,rt,rc,rv,sf,rf,hl,rpi,rd,rd',rg] <;> assumption

#print axioms Data.trace
end Division.Away
