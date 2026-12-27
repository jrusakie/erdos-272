import Explora.RaizNucleo

/- The tables of premiums of lem:rates, lem:five:tariff and lem:six:root in natural numbers, for
   the kernel, with their thresholds: size `k`, cost `c` of every crooked row and cost `t` of those that
   stay crooked after removing one site. In lem:rates `t = c`. -/
namespace Erdos272.Plano.Raiz

def n5 : List Prize := [(false,2,3,1),(false,1,4,1),(true,1,4,1),(true,1,6,2),(true,3,4,1)]
def n5x : List Prize := n5 ++
  [(false,2,3,1),(true,1,6,1),(true,3,8,1),(true,3,10,1),(true,7,12,1)]
def n7 : List Prize := [(false,2,3,1),(false,1,4,3),(false,1,9,1),(true,1,6,4),(true,3,8,1),
  (true,3,10,2),(true,4,9,1),(true,7,12,1)]
def n6 : List Prize := n7 ++ [(false,2,3,1),(true,2,9,1)]
def n7p : List Prize := n7 ++ [(false,2,5,1),(true,5,8,1),(true,7,12,1)]
def n8 : List Prize := [(false,2,3,1),(false,2,5,1),(false,1,4,2),(false,1,6,1),(true,1,6,2),
  (true,1,14,1),(true,2,9,1),(true,3,8,2),(true,3,10,2),(true,4,15,1),(true,5,8,1),(true,5,12,2)]
def n9 : List Prize := [(false,3,4,2),(false,2,5,3),(false,1,4,1),(false,1,6,2),(true,1,6,2),
  (true,1,8,3),(true,1,9,1),(true,1,12,2),(true,3,10,4),(true,4,9,1),(true,5,12,2),(true,7,18,1),
  (true,9,14,1)]
def r6 : List Prize := [(false,2,3,1),(false,1,4,1),(true,1,6,2)]
def r7 : List Prize := [(false,1,4,1),(false,2,5,1),(true,1,6,2),(true,1,8,1),(true,1,10,1),
  (true,1,12,1)]
def r8 : List Prize := [(false,1,4,2),(false,2,5,1),(false,2,3,1),(true,1,6,3),(true,1,8,2),
  (true,1,9,1),(true,1,10,2),(true,1,12,2)]
def r9 : List Prize := [(false,3,4,2),(false,2,7,2),(true,1,6,4),(true,1,8,2),(true,1,9,1),
  (true,1,10,3),(true,1,12,3),(true,1,14,1),(true,1,18,1)]

def rules : List Rule := [⟨5,3,4,n5⟩,⟨6,4,4,n5x⟩,⟨6,4,6,n6⟩,⟨7,4,8,n7⟩,⟨7,5,8,n7p⟩,⟨8,5,10,n8⟩,
  ⟨9,6,12,n9⟩,⟨6,3,3,r6⟩,⟨7,4,4,r7⟩,⟨8,5,5,r8⟩,⟨9,6,6,r9⟩]

end Erdos272.Plano.Raiz
