import GapUnblockJB12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB12 "article.tex" using GapUnblockJB12.Proofs
