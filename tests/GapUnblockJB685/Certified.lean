import GapUnblockJB685.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB685.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB685 "article.tex" using GapUnblockJB685.Proofs
