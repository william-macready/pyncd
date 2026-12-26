import pytest

from data_structure.TensorDSL import Reindex, Scatter, real_axis
from display.node_category import display_category


def test_display_category_reports_unrendered_scatter():
    x = real_axis('x', 2)
    scatter = Scatter(in_axes=(x,), out_shape=(3,), rows=((1, ((0, 1),)),))

    with pytest.raises(NotImplementedError, match='Scatter'):
        display_category(scatter)  # type: ignore[arg-type]


def test_display_category_renders_affine_reindex():
    x = real_axis('x', 3)
    y = real_axis('y', 2)
    reindex = Reindex(in_axes=(x,), out_axes=(y,), rows=((1, ((0, 1),)),))

    assert '1+y' in display_category(reindex).render()  # type: ignore[arg-type]
