import GapUnblockJB1832.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1832.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1832 "article.tex" using GapUnblockJB1832.Proofs
