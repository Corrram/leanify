import GapUnblockJB495.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB495.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB495 "article.tex" using GapUnblockJB495.Proofs
