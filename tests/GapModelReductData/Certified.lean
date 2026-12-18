import GapModelReductData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModelReductData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModelReductData "article.tex" using GapModelReductData.Proofs
