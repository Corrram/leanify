import GapUnblockJB913.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB913.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB913 "article.tex" using GapUnblockJB913.Proofs
