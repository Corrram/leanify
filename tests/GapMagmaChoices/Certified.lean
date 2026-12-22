import GapMagmaChoices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMagmaChoices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMagmaChoices "article.tex" using GapMagmaChoices.Proofs
