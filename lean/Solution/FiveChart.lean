import Solution.RightFour
namespace Erdos272.Diagram

lemma no_one_error {p a b c d e i j : ℕ} (h0 : p<a) (h1 : a<b) (h2 : b<c) (h3 : c<d)
    (h4 : d<e)
    (ab : i=a ∧ j=b ∨ p+b=2*a)
    (ac : i=a ∧ j=c ∨ p+c=2*a ∨ a+c=2*b)
    (ad : i=a ∧ j=d ∨ p+d=2*a ∨ a+d=2*b ∨ a+d=2*c)
    (ae : i=a ∧ j=e ∨ p+e=2*a ∨ a+e=2*b ∨ a+e=2*c ∨ a+e=2*d)
    (bc : i=b ∧ j=c ∨ p+c=2*b ∨ a+c=2*b)
    (bd : i=b ∧ j=d ∨ p+d=2*b ∨ a+d=2*b ∨ b+d=2*c)
    (be : i=b ∧ j=e ∨ p+e=2*b ∨ a+e=2*b ∨ b+e=2*c ∨ b+e=2*d) : False := by
  rcases ab with h|h
  · have ac' : p+c=2*a ∨ a+c=2*b := ac.resolve_left (by omega)
    have bc' : p+c=2*b ∨ a+c=2*b := bc.resolve_left (by omega)
    have hc : a+c=2*b := by omega
    have ad' : p+d=2*a ∨ a+d=2*c := by omega
    have bd' : p+d=2*b ∨ b+d=2*c := by omega
    have ae' : p+e=2*a ∨ a+e=2*c ∨ a+e=2*d := by omega
    have be' : p+e=2*b ∨ b+e=2*c ∨ b+e=2*d := by omega
    clear ac ad ae bc bd be
    omega
  · rcases ac with k|k|k
    · have h' : p+c=2*b ∨ a+c=2*b := by omega
      have h'' : p+d=2*a ∨ a+d=2*b ∨ a+d=2*c := by omega
      have h''' : p+d=2*b ∨ a+d=2*b ∨ b+d=2*c := by omega
      clear ad ae bc bd be
      omega
    · omega
    rcases ad with u|u|u|u
    · have h' : p+d=2*b ∨ a+d=2*b ∨ b+d=2*c := by omega
      have he : p+e=2*a ∨ a+e=2*b ∨ a+e=2*c ∨ a+e=2*d := by omega
      have he' : p+e=2*b ∨ a+e=2*b ∨ b+e=2*c ∨ b+e=2*d := by omega
      clear ae bc bd be
      omega
    · omega
    · omega
    have hb : i=b ∧ j=d := by omega
    omega

end Erdos272.Diagram
