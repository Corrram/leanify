import GapUnblockJB300.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB300.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB300 "article.tex" using GapUnblockJB300.Proofs
