import GapSequentialRepresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSequentialRepresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSequentialRepresentations "article.tex" using GapSequentialRepresentations.Proofs
