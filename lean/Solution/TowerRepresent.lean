import Solution.TowerShape

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma short_ap (h : FirstFour S ∨ Five S) (hs : 2 ≤ #S) : Good S := by
  rcases h with (hc|⟨a,b,c,hab,he,rfl⟩|⟨a,b,c,d,hab,he,he',rfl⟩)|⟨x,d,hd,hh,rfl⟩
  · obtain ⟨a,b,hab,rfl⟩ := ordered_two (le_antisymm hc hs)
    have hd : 0 < b-a := by omega
    have hh := run_good (a) hd (show 0 < 2 by decide)
    convert hh using 1
    ext z
    simp only [runs,mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases h0 : z = (a)+(b-a)*0
      · exact ⟨0,by decide,h0.symm⟩
      by_cases h1 : z = (a)+(b-a)*1
      · exact ⟨1,by decide,h1.symm⟩
      omega
    · rintro ⟨i,hi,he⟩
      interval_cases i <;> omega
  · have hd : 0 < b-a := by omega
    have hh := run_good (a) hd (show 0 < 3 by decide)
    convert hh using 1
    ext z
    simp only [runs,mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases h0 : z = (a)+(b-a)*0
      · exact ⟨0,by decide,h0.symm⟩
      by_cases h1 : z = (a)+(b-a)*1
      · exact ⟨1,by decide,h1.symm⟩
      by_cases h2 : z = (a)+(b-a)*2
      · exact ⟨2,by decide,h2.symm⟩
      omega
    · rintro ⟨i,hi,he⟩
      interval_cases i <;> omega
  · have hd : 0 < b-a := by omega
    have hh := run_good (a) hd (show 0 < 4 by decide)
    convert hh using 1
    ext z
    simp only [runs,mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases h0 : z = (a)+(b-a)*0
      · exact ⟨0,by decide,h0.symm⟩
      by_cases h1 : z = (a)+(b-a)*1
      · exact ⟨1,by decide,h1.symm⟩
      by_cases h2 : z = (a)+(b-a)*2
      · exact ⟨2,by decide,h2.symm⟩
      by_cases h3 : z = (a)+(b-a)*3
      · exact ⟨3,by decide,h3.symm⟩
      omega
    · rintro ⟨i,hi,he⟩
      interval_cases i <;> omega
  · have hh := run_good (x-2*d) hd (show 0 < 5 by decide)
    convert hh using 1
    ext z
    simp only [Construction.allFive,runs,mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases h0 : z = (x-2*d)+(d)*0
      · exact ⟨0,by decide,h0.symm⟩
      by_cases h1 : z = (x-2*d)+(d)*1
      · exact ⟨1,by decide,h1.symm⟩
      by_cases h2 : z = (x-2*d)+(d)*2
      · exact ⟨2,by decide,h2.symm⟩
      by_cases h3 : z = (x-2*d)+(d)*3
      · exact ⟨3,by decide,h3.symm⟩
      by_cases h4 : z = (x-2*d)+(d)*4
      · exact ⟨4,by decide,h4.symm⟩
      omega
    · rintro ⟨i,hi,he⟩
      interval_cases i <;> omega

lemma Trace.ap (ht : Trace F w) (hf : IsArithInterSet n F)
    (hs : S ∈ F) (hw : w S ≠ 0) (he : 2 ≤ #S) : Good S := by
  have hh := ht.ceiling hs hw
  rcases (show #S ≤ 5 ∨ #S = 6 ∨ #S = 7 by omega) with h|h|h
  · exact short_ap (ht.short_row hs hw h (card_pos.mp (by omega))) he
  · exact (ht.six hf hs hw h).1
  exact ht.seven hs hw h

end Tower
end Erdos272.Diagram
