import GapRightExactFunctorWhiskeredMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightExactFunctorWhiskeredMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightExactFunctorWhiskeredMaps "article.tex" using GapRightExactFunctorWhiskeredMaps.Proofs
