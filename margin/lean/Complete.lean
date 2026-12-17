import Conditional
import CertTable
namespace Simon.Stretch.Margin
theorem optimalMarginComplete (b:Nat) (hb:2≤b) :
    (∀ l m n, l<24*b → m<24*b → n<24*b →
      ∃ p ∈ candidates, ((measure p.1 b l m n:Int)-measure p.2 b l m n).natAbs ≤ b/2) ∧
    (∀ p ∈ candidates, b/2 ≤ ((probe p.1 b (b/2):Int)-probe p.2 b (b/2)).natAbs) :=
  conditionalOptimalMargin certificate b hb
#print axioms optimalMarginComplete
end Simon.Stretch.Margin
