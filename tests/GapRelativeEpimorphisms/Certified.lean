import GapRelativeEpimorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelativeEpimorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelativeEpimorphisms "article.tex" using GapRelativeEpimorphisms.Proofs
