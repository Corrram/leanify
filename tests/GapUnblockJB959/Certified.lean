import GapUnblockJB959.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB959.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB959 "article.tex" using GapUnblockJB959.Proofs
