import Solution.Orient12
import Solution.TwoCovers

namespace Erdos272.Check.Twelve
open Finset Diagram
open scoped Classical
variable {F G : Family} {k a b c X Y : ℕ}

def broad (a : ℕ) := base12 &&& guards 12 palette12 (maskRun a 1 9)

def narrow (a b c : ℕ) :=
  avoid 12 base12 (nines 12) &&& guards 12 palette12 (maskRun a 1 7)
    &&& guards 12 palette12 (maskRun b 1 7) &&& guards 12 palette12 (maskRun c 1 7)

def Big := ∀ a : ℕ, 1 ≤ a → a ≤ 2 → Bound12 (broad a)
def Little := ∀ a b c : ℕ, 1 ≤ a → a<b → b<c → c ≤ 6 → a+b+c ≤ 10 → Bound12 (narrow a b c)

lemma both {V : Finset ℕ} (h : Inside V X) (h' : Inside V Y) : Inside V (X &&& Y) := by
  intro x hx
  rw [Nat.testBit_and,h _ hx,h' _ hx];rfl

lemma guard7 (hf : IsArithInterSet 12 F) (hu : G ⊆ F) (ha : 1 ≤ a)
    (h : Contains F a 7) : Inside (G.image word) (guards 12 palette12 (maskRun a 1 7)) := by
  obtain ⟨S,hs,h⟩ := h
  have hp : runs a 1 7 ∈ reserve F := mem_biUnion.mpr
    ⟨_,hs,mem_sept.mpr ⟨h,run_card _ (by decide) _,run_good _ (by decide) (by decide)⟩⟩
  rw [← mask_run ha]
  exact fun x hx ↦ guarded catalog12 hf hp x (image_mono _ hu hx)

lemma selected (big : Big) (little : Little) (hf : IsArithInterSet 12 F) (hs : Oriented F)
    (hG : G ⊆ F) (hi : Inside (G.image word) base12)
    (hg : Clique palette12 (G.image word)) (hb : SizeBits (G.image word) 12) :
    #(G.image word) ≤ 68 := by
  rcases hs with ⟨a,ha,ha',S,hS,h⟩|⟨hh,a,b,c,ha,hab,hbc,hc,he,hA,hB,hC⟩
  · apply big a ha ha' _ hg _ hb (Nat.zero_le _)
    apply both hi
    rw [← mask_run ha]
    exact fun x hx ↦ nine_guard catalog12 hf hS h x (image_mono _ hG hx)
  have he' : Inside (G.image word) (avoid 12 base12 (nines 12)) := by
    intro x hx
    apply avoid_spec (hi _ hx) (hb _ hx)
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    exact free_nine hf hh (hG hS)
  exact little a b c ha hab hbc hc he _ hg
    (both (both (both he' (guard7 hf hG ha hA)) (guard7 hf hG (by omega) hB))
      (guard7 hf hG (by omega) hC)) hb (Nat.zero_le _)

lemma exclude (big : Big) (little : Little) (hf : IsArithInterSet 12 F)
    (hst : erdos_272.answer 12 < #F) (hs : Oriented F) : False := by
  let G := F.filter fun S ↦ 3 ≤ #S
  have hg : G ⊆ F := filter_subset _ _
  have hb : ∀ S ∈ F, S ⊆ Icc 1 12 := fun _ h ↦ mem_powerset.mp (hf.1 h)
  have he : #(G.image word) = #G :=
    card_image_iff.mpr (fun _ hx _ hy ↦ word_inj (hb _ (hg hx)) (hb _ (hg hy)))
  have hi : Inside (G.image word) base12 := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    rw [base12,Nat.testBit_and,Bool.and_eq_true,pool,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,mask_test (hb _ (hg hS))]
    exact ⟨word_proper hf (by decide) hst (hg hS),(mem_filter.mp hS).2⟩
  have hsmall : F \ G ⊆ F.filter (fun S ↦ #S=2) := by
    intro S h
    obtain ⟨hS,hh⟩ := mem_sdiff.mp h
    have := strict_size (by decide) hf hst hS
    exact mem_filter.mpr ⟨hS,by_contra fun h ↦ hh (mem_filter.mpr ⟨hS,by omega⟩)⟩
  have h1 := (card_le_card hsmall).trans (pairs_le_one hf hst)
  have h2 := card_sdiff_add_card_eq_card hg
  obtain ⟨hcl,_,hbits,_⟩ := start (by decide) hf hst catalog12
  have hu : G.image word ⊆ F.image word := image_mono _ hg
  have hs' := selected big little hf hs hg hi
    (fun x hx y hy ↦ hcl x (hu hx) y (hu hy)) (fun x hx ↦ hbits x (hu hx))
  rw [show erdos_272.answer 12 = 69 by decide] at hst
  omega

theorem solve (big : Big) (little : Little) : maxArithInterCard 12 = erdos_272.answer 12 := by
  refine le_antisymm ((max_le_iff _ _).mpr ?_) (lower_bound _ (by decide))
  intro F hf
  by_contra! hst
  rcases orient hf hst with hh|hh
  · exact exclude big little hf hst hh
  exact exclude big little (Reflection.legal hf) (by rwa [Reflection.card hf.1]) hh

end Erdos272.Check.Twelve
