import Solution.BracketStep

namespace Erdos272.Bracket
open Finset Diagram Diagram.Interior Intervals Stock Core Erdos272.Star Scale Wu
open scoped Classical
variable {F H G J A B : Family} {n a b h x y z d k l i j p g t u v r : ℕ}
  {S T U R P Q : Row} {e : Cord} {w : Row → ℚ} {s : ℚ} {c : Row → Cord → ℚ}

def Bare (S : Row) (e : Cord) : Prop := ∀ R ⊆ S, Good R → ¬ Filled e R

lemma layer_fill (h : Layer x g S r) (hg : 0 < g) (hr : 1 < r) :
    Filled (x,x+g) S := by
  have hx := h.2 0 (by omega)
  have hy := h.2 r le_rfl
  have hz := h.2 1 (by omega)
  have hp := pitch_pos hg h.1
  have hl := Nat.div_lt_self hg hr
  rw [mul_zero,add_zero] at hx
  rw [Nat.div_mul_cancel h.1] at hy
  rw [mul_one] at hz
  exact ⟨hx,hy,_,hz,Nat.lt_add_of_pos_right hp,Nat.add_lt_add_left hl x⟩

lemma fill_layer (h : Good S) (hg : 0 < g) (he : Filled (x,x+g) S) :
    ∃ r, 1 < r ∧ Layer x g S r := by
  obtain ⟨hx,hy,z,hz,h1,h2⟩ := he
  change x < z at h1
  change z < x+g at h2
  obtain ⟨r,hp,ho⟩ := ap_order hg h hx hy
  refine ⟨r,?_,hp.1⟩
  have hr := Nat.pos_of_dvd_of_pos hp.1.1 hg
  by_contra! hne
  rw [show r=1 by omega,Nat.div_one] at ho
  rcases ho z hz with ⟨i,hi,_⟩|⟨i,hi,_⟩
  · omega
  have h0 : 1 ≤ i := by
    by_contra! hu
    rw [show i=0 by omega,mul_zero] at hi
    omega
  have := Nat.mul_le_mul_left g h0
  rw [mul_one] at this
  omega

lemma no_bare (hb : S ⊆ Icc 1 n) (hw : ¬ witnessed h S x y)
    (hx : x ≠ h) (hy : y ≠ h) (hxy : x < y)
    (hmin : ∀ a ∈ S, ∀ b ∈ S, a < b → a ≠ h → b ≠ h → b-a < y-x → witnessed h S a b) :
    Bare S (x,y) := by
  intro R hr hg hf
  have hh : h ∉ R := fun hh ↦ hw ⟨R,hr,hg,hh,hf.1,hf.2.1⟩
  obtain ⟨r,hr',hl⟩ := fill_layer hg (x:=x) (g:=y-x) (by omega)
    (by rwa [Nat.add_sub_of_le hxy.le])
  let d := (y-x)/r
  have hd : 0 < d := pitch_pos (by omega) hl.1
  have hu : d < y-x := Nat.div_lt_self (by omega) hr'
  have hz : x+d ∈ R := by simpa [d] using hl.2 1 hr'.le
  have ht : y-d ∈ R := by
    have he := Nat.div_mul_cancel hl.1
    have ha := hl.2 (r-1) (by omega)
    rw [Nat.mul_sub,mul_one] at ha
    rwa [show x+((y-x)/r*r - (y-x)/r)=y-d by unfold d;omega] at ha
  have h1 := hmin x (hr hf.1) _ (hr hz) (by omega) hx (fun he ↦ hh (he ▸ hz)) (by omega)
  have h2 := hmin _ (hr ht) y (hr hf.2.1) (by omega) (fun he ↦ hh (he ▸ ht)) hy (by omega)
  have he : y-d+d=y := by omega
  exact hw (join hb hx hy h1 (show witnessed h S (y-d) (y-d+d) by
    rwa [he]) he
    (by rw [show Nat.dist x y=y-x by unfold Nat.dist;omega]; exact Nat.div_dvd_of_dvd hl.1))

lemma bad_exists (hb : S ⊆ Icc 1 n) (hh : h ∈ S) (hs : 2 ≤ #S) (hn : ¬Good S) :
    ∃ e ∈ edges (S.erase h), Bare S e ∧ ¬ witnessed h S e.1 e.2 := by
  have hbad : ¬EndTransfer.Quiet S h :=
    fun ht ↦ hn (EndTransfer.Quiet.good ht hs hb hh)
  unfold EndTransfer.Quiet at hbad
  push Not at hbad
  obtain ⟨x,hx,y,hy,hl,hx',hy',_,hn'⟩ := hbad
  let E := (edges (S.erase h)).filter fun e ↦ ¬witnessed h S e.1 e.2
  have he : (x,y) ∈ E := mem_filter.mpr ⟨mem_edges.mpr
    ⟨mem_erase.mpr ⟨hx',hx⟩,mem_erase.mpr ⟨hy',hy⟩,hl⟩,hn'⟩
  obtain ⟨⟨u,v⟩,hu,hmin⟩ := exists_min_image E (fun e ↦ e.2-e.1) ⟨(x,y),he⟩
  obtain ⟨hv,hw⟩ := mem_filter.mp hu
  obtain ⟨hu',hv',huv⟩ := mem_edges.mp hv
  refine ⟨_,hv,no_bare hb hw (mem_erase.mp hu').1 (mem_erase.mp hv').1 huv ?_,hw⟩
  intro i hi j hj hij hi' hj' hw'
  by_contra hq
  exact hw'.not_ge (hmin (i,j) (mem_filter.mpr ⟨mem_edges.mpr
    ⟨mem_erase.mpr ⟨hi',hi⟩,mem_erase.mpr ⟨hj',hj⟩,hij⟩,hq⟩))

lemma private_bare (hf : IsArithInterSet n H) (hc : Centered H h)
    (hs : S ∈ H) (hl : 2 ≤ #S) (hn : ¬Good S) :
    ∃ e ∈ edges (S.erase h), Bare S e ∧ ∀ T ∈ H, e ∈ edges T → T=S := by
  obtain ⟨⟨x,y⟩,he,hb,hw⟩ := bad_exists (board_sub hf _ hs) (hc _ hs) hl hn
  refine ⟨_,he,hb,?_⟩
  intro T ht he'
  by_contra hne
  obtain ⟨hx,hy,_⟩ := mem_edges.mp he
  obtain ⟨hx',hy',_⟩ := mem_edges.mp he'
  exact hw ⟨S ∩ T,inter_subset_left,hf.2 hs ht (Ne.symm hne),mem_inter.mpr ⟨hc _ hs,hc _ ht⟩,
    mem_inter.mpr ⟨(mem_erase.mp hx).2,hx'⟩,mem_inter.mpr ⟨(mem_erase.mp hy).2,hy'⟩⟩

end Erdos272.Bracket
