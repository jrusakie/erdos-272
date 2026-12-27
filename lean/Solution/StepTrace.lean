import Solution.Fault
namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

lemma extends_witness (hh : 0 < h) (hhx : h < x) (hd : 0 < d)
    (hn : Next S x d) (hk : x+d*i=y) (hr : ∀ j ≤ i, x+d*j ∈ S)
    (hw : witnessed h S x (x+d)) : witnessed h S x y := by
  obtain ⟨A,ha,hg,hh',hx,hd'⟩ := hw
  obtain ⟨r,ho,hp⟩ := Wu.ap_order hd hg hx hd'
  have hu := ho.1.2 1 (Nat.pos_of_dvd_of_pos ho.1.1 hd)
  rw [mul_one] at hu
  have ht := Wu.pitch_pos hd ho.1.1
  have hl := hn.2.2 _ (ha hu) (by omega)
  have he : d/r=d := le_antisymm (Nat.div_le_self _ _) (by omega)
  rw [he] at hp
  rcases hp h hh' with ⟨l,hl',hleft⟩|⟨k,hk',_⟩
  · have hs : grid x d l i ⊆ S := by
      intro t ht
      simp only [grid,mem_union,mem_image,mem_range,Nat.lt_succ_iff] at ht
      rcases ht with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · exact ha (hleft j hj)
      · exact hr j hj
    refine ⟨grid x d l i,hs,Wu.grid_good hd (by omega),?_,?_,?_⟩
    · rw [show h=x-d*l by omega]
      exact in_left le_rfl
    · simpa using (in_left (h:=x) (d:=d) (r:=i) (show 0 ≤ l by omega))
    · rw [← hk]
      exact in_right le_rfl
  · omega

lemma trace_first (hg : Good (S ∩ Icc x y)) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hxz : x < z) (hzy : z < y) :
    ∃ d k, 0 < d ∧ x+d < y ∧ Next S x d ∧ x+d*k=y ∧ ∀ j ≤ k, x+d*j ∈ S := by
  have xu : x ∈ S ∩ Icc x y := mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have yu : y ∈ S ∩ Icc x y := mem_inter.mpr ⟨hy,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have zu : z ∈ S ∩ Icc x y := mem_inter.mpr ⟨hz,mem_Icc.mpr ⟨hxz.le,hzy.le⟩⟩
  obtain ⟨d,hp⟩ := good_paths hg (Subset.refl _) xu
  have ha : ∀ w ∈ S, x < w → w ≤ y → x+d ≤ w := by
    intro w hw hwx hwy
    rcases hp w (mem_inter.mpr ⟨hw,mem_Icc.mpr ⟨hwx.le,hwy⟩⟩) with ⟨k,hk,_⟩|⟨k,hk,_⟩
    · omega
    · have hk' : 1 ≤ k := by
        by_contra! h
        rw [show k=0 by omega,mul_zero] at hk
        omega
      have hh := Nat.mul_le_mul_left d hk'
      rw [mul_one] at hh
      omega
  have hlt := (ha z (mem_inter.mp zu).1 hxz hzy.le).trans_lt hzy
  rcases hp _ yu with ⟨k,hk,_⟩|⟨k,hk,hf⟩
  · omega
  have hk1 : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero] at hk
    omega
  have hd : 0 < d := by
    by_contra! h
    rw [show d=0 by omega,zero_mul] at hk
    omega
  have hstep := (mem_inter.mp (hf 1 hk1)).1
  rw [mul_one] at hstep
  refine ⟨d,k,hd,hlt,⟨hx,hstep,?_⟩,hk,fun j hj ↦ (mem_inter.mp (hf j hj)).1⟩
  intro t ht hxt
  rcases le_total t y with hl|hl
  · exact ha t ht hxt hl
  · omega

lemma first_fault (hc : Cut H D h c) (hs : S ∈ H) (hh : 0 < h) (hp : (x,y) ∈ D)
    (he : (x,y) ∈ edges S) (hw : ¬ witnessed h S x y) :
    ∃ a, x < a ∧ a < y ∧ (x,a) ∈ faults S h D := by
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  obtain ⟨⟨z,hz,hxz,hzy⟩,hg⟩ := hc.inside _ hp S hs he
  obtain ⟨d,k,hd,hl,hn,hk,hr⟩ := trace_first hg hx hy hz hxz hzy
  have hhx : h < x := (hc.position _ hp).1
  have hn' : (x,x+d) ∉ D := by
    intro hd'
    have hE := mem_edges.mpr ⟨hx,hn.2.1,(by omega : x < x+d)⟩
    obtain ⟨u,hu,hxu,hux⟩ := (hc.inside _ hd' S hs hE).1
    exact hux.not_ge (hn.2.2 u hu hxu)
  exact ⟨x+d,by omega,hl,arc_eq (by omega : x ≤ x+d) ▸
    arc_fault hx hn.2.1 (by omega) (by omega) (by omega)
    (by rwa [arc_eq (by omega : x ≤ x+d)]) (fun hw' ↦ hw (extends_witness hh hhx hd hn hk hr hw'))⟩

end Erdos272.Scale
