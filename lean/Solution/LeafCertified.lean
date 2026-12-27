import Solution.LeafPlan

namespace Erdos272.Cross.Solver
variable {e n N l k t w i j : ℕ}

def Certified (e n N l k t w : ℕ) := ∃ z, verify e z n N l k t w = true

lemma leafCert (z : Plan) (hv : verify e z n N l k t w = true) : Certified e n N l k t w :=
  ⟨z,hv⟩

lemma sideCert (a : Certified e n N l ((l+k)/2) t w)
    (b : Certified e n N ((l+k)/2+1) k t w) : Certified e n N l k t w := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨.side x y,by simp only [verify,hx,hy,Bool.and_self]⟩

lemma sizeCert (a : Certified e n N l k t ((t+w)/2))
    (b : Certified e n N l k ((t+w)/2+1) w) : Certified e n N l k t w := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨.size x y,by simp only [verify,hx,hy,Bool.and_self]⟩

lemma timeCert (i j : ℕ)
    (h : (valid n ((n+N)/2) i && valid ((n+N)/2+1) N j) = true)
    (a : Certified e n ((n+N)/2) l (min k ((n+N)/2-3)) (max t i) (min w ((n+N)/2/2+1)))
    (b : Certified e ((n+N)/2+1) N l k (max t j) w) : Certified e n N l k t w := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨.time i j x y,by simp only [verify,hx,hy,h,Bool.and_self]⟩

lemma checked (i : ℕ) (hv : valid n N i = true)
    (a : Certified e n N 0 (N-3) (max 3 i) (N/2+1)) : Clear e n N := by
  obtain ⟨z,hz⟩ := a
  exact pass_sound i z (by simp only [pass,hv,hz,Bool.and_self])

end Erdos272.Cross.Solver
