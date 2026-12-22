import GapUnblockJB819.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB819.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB819 "article.tex" using GapUnblockJB819.Proofs
