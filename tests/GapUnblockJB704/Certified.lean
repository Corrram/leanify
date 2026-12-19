import GapUnblockJB704.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB704.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB704 "article.tex" using GapUnblockJB704.Proofs
