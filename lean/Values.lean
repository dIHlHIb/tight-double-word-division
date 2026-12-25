import Division
import Evaluation
open Binary
namespace Division

/-- Parameters i,j,L,d0,m from section 6, with R=N². -/
def family (N i j L m : Int) :=
  let R := N*N
  (R+2*(i+j+1)*N, N-m, R+2*j*N, -(N-L))

def check (N i j L d0 m : Int) : Bool :=
  let R := N*N
  let (x,a,y,b) := family N i j L m
  let q := run false N R x a y b
  let U := 3*N-d0-6*j+8
  rn N x == x && rn N a == a && rn N y == y && rn N b == b &&
    rn N (x+a) == x && rn N (y+b) == y &&
    q.t == R+2*i*N && q.c == x*R && q.s == x*R && q.h == (x-2*N)*R &&
    q.v == -(N+2*i-L-2)*R && q.pi + q.d == (3*N-d0+2)*R &&
    q.delta == (3*N-d0)*R && q.g == U*R &&
    q == run true N R x a y b &&
    2*N*N*errorNumerator R x a y b q < 17*(x+a)*(R*R)

def vector53 := check (radix 53) 47453132 47453134 142359401 664343832 545568930
#eval vector53
#eval let N := radix 53
      let R := N*N
      let (x,a,y,b) := family N 47453132 47453134 142359401 545568930
      let q := run false N R x a y b
      errorNumerator R x a y b q * N*N * 40564820062143002744143459754927 ==
        344800955093112487801572501222978 * (x+a) * (R*R)

end Division
namespace Division
open Binary
set_option maxRecDepth 4096 in
theorem check53 : vector53 = true := by
  simp -zeta only [vector53,check,family,run,fast,divide,rn,checkStep]
  decide +kernel
#print axioms check53
end Division
