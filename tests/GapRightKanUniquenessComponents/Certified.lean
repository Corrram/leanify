import GapRightKanUniquenessComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightKanUniquenessComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightKanUniquenessComponents "article.tex" using GapRightKanUniquenessComponents.Proofs
