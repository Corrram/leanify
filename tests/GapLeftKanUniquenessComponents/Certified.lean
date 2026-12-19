import GapLeftKanUniquenessComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftKanUniquenessComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftKanUniquenessComponents "article.tex" using GapLeftKanUniquenessComponents.Proofs
