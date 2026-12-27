import Solution.LongRank
import Solution.MeetRun

namespace Erdos272.Diagram
open Finset Check Intervals
open scoped Classical
variable {F G : Family} {S T P Q U : Row} {n a d : ℕ}

def stride (P : Row) := (last P - first P)/6
def xCode (P : Row) : Cord := (first P, first P + 3*stride P)
def yCode (P : Row) : Cord := (first P, first P + 2*stride P)
def suffix6 (P : Row) := runs (first P + stride P) (stride P) 6

lemma sept_cases (hp : P ∈ reserve F) :
    ∃ a d, 0 < d ∧ P = runs a d 7 := by
  obtain ⟨S,_,hh⟩ := mem_biUnion.mp hp
  obtain ⟨_,hc,hg⟩ := mem_sept.mp hh
  obtain ⟨a,d,hd,he⟩ := run_set (by omega) hg
  rw [hc] at he
  exact ⟨_,_,hd,he⟩

lemma sept_in (hu : F ⊆ U.powerset) (hp : P ∈ reserve F) : P ⊆ U := by
  obtain ⟨S,hs,hh⟩ := mem_biUnion.mp hp
  exact (mem_sept.mp hh).1.trans (mem_powerset.mp (hu hs))

lemma stride_runs (a d : ℕ) : stride (runs a d 7) = d := by
  obtain ⟨hx,hy⟩ := run_ends a d 6
  rw [stride,hx,hy]; omega

lemma codes_runs (a : ℕ) (hd : 0 < d) :
    xCode (runs a d 7) = (a,a+3*d) ∧ yCode (runs a d 7) = (a,a+2*d) ∧
    prefix6 (runs a d 7) = runs a d 6 ∧ suffix6 (runs a d 7) = runs (a+d) d 6 := by
  simp only [xCode,yCode,suffix6,(run_ends a d 6).1,stride_runs,prefix_run a hd,and_self]

lemma codes_inj (hp : P ∈ reserve F) (hq : Q ∈ reserve F)
    (he : xCode P = xCode Q ∨ yCode P = yCode Q ∨ prefix6 P = prefix6 Q ∨ suffix6 P = suffix6 Q) :
    P=Q := by
  obtain ⟨a,d,hd,rfl⟩ := sept_cases hp
  obtain ⟨b,e,he',rfl⟩ := sept_cases hq
  obtain ⟨h1,h2,h3,h4⟩ := codes_runs a hd
  obtain ⟨k1,k2,k3,k4⟩ := codes_runs b he'
  simp only [h1,h2,h3,h4,k1,k2,k3,k4,Prod.mk.injEq] at he
  have hh (i j : ℕ) (h : runs i d 6 = runs j e 6) : i=j ∧ d=e := by
    have hu := congrArg first h
    have hv := congrArg last h
    rw [(run_ends i d 5).1,(run_ends j e 5).1] at hu
    rw [(run_ends i d 5).2,(run_ends j e 5).2] at hv
    omega
  rcases he with h|h|h|h
  · rw [h.1,show d=e by omega]
  · rw [h.1,show d=e by omega]
  · obtain ⟨rfl,rfl⟩ := hh _ _ h
    rfl
  · have := hh _ _ h
    rw [show a=b by omega,show d=e by omega]

lemma trace_sub (hp : P ∈ reserve F) :
    three (xCode P) ⊆ P ∧ four (yCode P) ⊆ P ∧ prefix6 P ⊆ P ∧ suffix6 P ⊆ P := by
  obtain ⟨a,d,hd,rfl⟩ := sept_cases hp
  obtain ⟨h1,h2,h3,h4⟩ := codes_runs a hd
  rw [h1,h2,h3,h4]
  have hx : ∀ i < 7, a+i*d ∈ runs a d 7 :=
    fun i hi ↦ by rw [mul_comm i];exact at_run _ _ hi
  have ha := hx 0 (by decide)
  simp only [zero_mul,add_zero] at ha
  have hb := hx 6 (by decide)
  constructor
  · simp only [three,insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hx _ (by decide),by rwa [show 2*(a+3*d)-a=a+6*d by omega]⟩
  constructor
  · simp only [four,insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hx _ (by decide),by rw [show 2*(a+2*d)-a=a+4*d by omega];exact hx _ (by decide),
      by rwa [show 3*(a+2*d)-2*a=a+6*d by omega]⟩
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact at_run _ _ ((mem_range.mp hi).trans (by decide))
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have := mem_range.mp hi
  exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),by rw [Nat.mul_succ];omega⟩

lemma code_bounds (hu : F ⊆ U.powerset) (hp : P ∈ reserve F) :
    xCode P ∈ edges U ∧ yCode P ∈ edges U ∧
    prefix6 P ∈ windows U ∧ suffix6 P ∈ windows U ∧ first (prefix6 P) < first (suffix6 P) := by
  have h := sept_in hu hp
  obtain ⟨hx,hy,hl,hr⟩ := trace_sub hp
  obtain ⟨a,d,hd,rfl⟩ := sept_cases hp
  obtain ⟨h1,h2,h3,h4⟩ := codes_runs a hd
  rw [h1] at hx
  rw [h2] at hy
  rw [h3] at hl
  rw [h4] at hr
  rw [h1,h2,h3,h4,(run_ends a d 5).1,(run_ends (a+d) d 5).1]
  simp only [three,four,insert_subset_iff,singleton_subset_iff] at hx hy
  exact ⟨mem_edges.mpr ⟨h hx.1,h hx.2.1,by omega⟩,mem_edges.mpr ⟨h hy.1,h hy.2.1,by omega⟩,
    mem_windows.mpr ⟨hl.trans h,run_card _ hd _,run_good _ hd (by decide)⟩,
    mem_windows.mpr ⟨hr.trans h,run_card _ hd _,run_good _ hd (by decide)⟩, by omega⟩

end Erdos272.Diagram
