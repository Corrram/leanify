import GapUnderCommaProjections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnderCommaProjections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnderCommaProjections "article.tex" using GapUnderCommaProjections.Proofs
