import GapAffineModuleStalks.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAffineModuleStalks.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAffineModuleStalks "article.tex" using GapAffineModuleStalks.Proofs
