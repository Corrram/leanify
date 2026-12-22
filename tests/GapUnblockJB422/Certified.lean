import GapUnblockJB422.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB422.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB422 "article.tex" using GapUnblockJB422.Proofs
