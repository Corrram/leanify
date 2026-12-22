import GapUnblockJB258.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB258.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB258 "article.tex" using GapUnblockJB258.Proofs
