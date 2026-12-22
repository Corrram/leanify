import GapEnrichedElements.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEnrichedElements.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEnrichedElements "article.tex" using GapEnrichedElements.Proofs
