import GapUnblockJB542.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB542.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB542 "article.tex" using GapUnblockJB542.Proofs
