import GapNormalClosureChoices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNormalClosureChoices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNormalClosureChoices "article.tex" using GapNormalClosureChoices.Proofs
