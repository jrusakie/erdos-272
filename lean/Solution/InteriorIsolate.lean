import Solution.InteriorSqueeze

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma System.isolate (h : System n F w) (hp : Peak F e) (ht : T ∈ F) (hu : U ∈ F)
    (lt : Line T e) (ht4 : #T=4)
    (hl : Line U e → first T ≤ first U) (hr : Line U e → last U ≤ last T) :
    (if Next U (first T) e then w U else 0) +
    (if Next U (first T+2*e) e then w U else 0) -
    (if Next U (first T+e) e then w U else 0) = if U=T then w U else 0 := by
  have he := hp.1
  by_cases lu : Line U e
  swap
  · have hn : ∀ x, ¬Next U x e := fun _ hq ↦ lu (with_pitch h hu he hq)
    have hne : U ≠ T := by rintro rfl; exact lu lt
    simp [hn,hne]
  rcases aligned h hp ht hu lt lu ht4 (hl lu) (hr lu) with rfl|⟨hc,hf⟩|⟨hc,hf⟩
  · have h0 := start_next lu he (show 0+1 < #U by omega)
    have h1 := start_next lu he (show 1+1 < #U by omega)
    have h2 := start_next lu he (show 2+1 < #U by omega)
    rw [mul_zero,add_zero] at h0
    rw [mul_one] at h1
    rw [mul_comm e 2] at h2
    simp [h0,h1,h2]
  · have hne : U ≠ T := by rintro rfl;omega
    have hu' := line_final lu (by omega)
    have h0 := start_next lu he (show 0+1 < #U by omega)
    have h1 := start_next lu he (show 1+1 < #U by omega)
    rw [mul_zero,add_zero,hf] at h0
    rw [mul_one,hf] at h1
    have h2 : ¬ Next U (first T+2*e) e := fun hh ↦ by
      have := (site_bounds hh.2.1).2
      omega
    simp [h0,h1,h2,hne]
  · have hne : U ≠ T := by rintro rfl;omega
    have h1 := start_next lu he (show 0+1 < #U by omega)
    have h2 := start_next lu he (show 1+1 < #U by omega)
    rw [mul_zero,add_zero,hf] at h1
    rw [mul_one,hf,show first T+e+e=first T+2*e by omega] at h2
    have h0 : ¬ Next U (first T) e := fun hh ↦ by
      have := (site_bounds hh.1).1
      omega
    simp [h0,h1,h2,hne]

lemma System.vanish (h : System n F w) (hp : Peak F e) (ht : T ∈ F)
    (lt : Line T e) (ht4 : #T=4)
    (hl : ∀ U ∈ F, Line U e → first T ≤ first U)
    (hr : ∀ U ∈ F, Line U e → last U ≤ last T) : False := by
  have he := hp.1
  have h0 := start_next lt he (show 0+1 < #T by omega)
  have h1 := start_next lt he (show 1+1 < #T by omega)
  have h2 := start_next lt he (show 2+1 < #T by omega)
  rw [mul_zero,add_zero] at h0
  rw [mul_one] at h1
  rw [mul_comm e 2] at h2
  have hh := sum_congr (s₁:=F) rfl fun U hu ↦ h.isolate hp ht hu lt ht4 (hl U hu) (hr U hu)
  rw [sum_sub_distrib,sum_add_distrib,h.balance he ht h0,h.balance he ht h1,
    h.balance he ht h2,sum_ite_eq',ite_eq_left ht] at hh
  exact h.active _ ht (by linarith)

theorem System.empty (h : System n F w) (hn : F.Nonempty) : False := by
  choose! f hf hL using fun S hs ↦ h.line (S:=S) hs
  obtain ⟨A,ha,hmax⟩ := exists_max_image F f hn
  let e := f A
  have hp : Peak F e := by
    refine ⟨hf _ ha,?_⟩
    intro S hs d hd ld
    have hm := ld.1
    have hu := start_next ld hd (show 0+1 < #S by omega)
    exact (pitch (hL S hs) (hf _ hs) hd hu).symm.le.trans (hmax _ hs)
  let G := F.filter fun T ↦ Line T e
  have hn' : G.Nonempty := ⟨A,mem_filter.mpr ⟨ha,hL _ ha⟩⟩
  obtain ⟨T,ht,hl⟩ := exists_min_image G first hn'
  obtain ⟨U,hu,hr⟩ := exists_max_image G last hn'
  obtain ⟨ht,lt⟩ := mem_filter.mp ht
  obtain ⟨hu,lu⟩ := mem_filter.mp hu
  obtain ⟨S,hs,ls,hs4,hf',he'⟩ := h.tight hp ht hu lt lu
    (fun V hv lv ↦ hl V (mem_filter.mpr ⟨hv,lv⟩)) (fun V hv lv ↦ hr V (mem_filter.mpr ⟨hv,lv⟩))
  exact h.vanish hp hs ls hs4
    (fun V hv lv ↦ hf'.le.trans (hl V (mem_filter.mpr ⟨hv,lv⟩)))
    (fun V hv lv ↦ (hr V (mem_filter.mpr ⟨hv,lv⟩)).trans he'.ge)

end Interior
end Erdos272.Diagram
