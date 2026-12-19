import GapUnblockJB583.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB583.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB583 "article.tex" using GapUnblockJB583.Proofs
