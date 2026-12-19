import GapUnblockJB997.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB997.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB997 "article.tex" using GapUnblockJB997.Proofs
