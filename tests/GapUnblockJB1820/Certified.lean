import GapUnblockJB1820.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1820.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1820 "article.tex" using GapUnblockJB1820.Proofs
