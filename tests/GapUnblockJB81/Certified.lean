import GapUnblockJB81.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB81.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB81 "article.tex" using GapUnblockJB81.Proofs
