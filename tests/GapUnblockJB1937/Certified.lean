import GapUnblockJB1937.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1937.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1937 "article.tex" using GapUnblockJB1937.Proofs
