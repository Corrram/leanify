import GapUnblockJB908.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB908.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB908 "article.tex" using GapUnblockJB908.Proofs
