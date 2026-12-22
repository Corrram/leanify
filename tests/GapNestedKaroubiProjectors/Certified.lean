import GapNestedKaroubiProjectors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNestedKaroubiProjectors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNestedKaroubiProjectors "article.tex" using GapNestedKaroubiProjectors.Proofs
