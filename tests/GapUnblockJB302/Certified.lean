import GapUnblockJB302.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB302.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB302 "article.tex" using GapUnblockJB302.Proofs
