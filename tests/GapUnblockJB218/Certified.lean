import GapUnblockJB218.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB218.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB218 "article.tex" using GapUnblockJB218.Proofs
