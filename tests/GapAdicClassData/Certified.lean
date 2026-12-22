import GapAdicClassData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdicClassData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdicClassData "article.tex" using GapAdicClassData.Proofs
