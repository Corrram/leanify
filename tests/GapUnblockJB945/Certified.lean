import GapUnblockJB945.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB945.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB945 "article.tex" using GapUnblockJB945.Proofs
