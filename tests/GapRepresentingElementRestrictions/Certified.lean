import GapRepresentingElementRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRepresentingElementRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRepresentingElementRestrictions "article.tex" using GapRepresentingElementRestrictions.Proofs
