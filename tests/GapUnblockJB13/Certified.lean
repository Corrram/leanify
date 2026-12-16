import GapUnblockJB13.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB13.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB13 "article.tex" using GapUnblockJB13.Proofs
