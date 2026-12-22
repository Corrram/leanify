import GapUnblockJB197.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB197.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB197 "article.tex" using GapUnblockJB197.Proofs
